# A predecessor bit at an indexed instruction

[Current checkpoint](../ESTADO.md) · [Verification](../PROGRESS.md#staged-predecessor-checkpoint) · [Design decisions](research-decisions.md#why-use-a-restoring-overlay)

## Contract

Let x be a canonical pointed input, N its encoded bit length, s a state, and i the address of an indexed X, G or strong U instruction with coalition c. Write A for the first successor field of row s, E for the number of joint profiles there, D for the **unary menu length** and k for the player count. D here differs from the binary field width in the [stream construction](successor-stream.md).

[StagedPredecessor.semantic](../ATL/Complexity/StagedPredecessor.lean) gives one fixed, deterministic, one-head machine. If the staged report represents a set P, the returned bit is true exactly when the coalition can force the next state into P from s. In particular, at G or U the call computes one predecessor bit for the supplied iteration argument. It does not evaluate that temporal operator. The caller supplies the following tape.

- The persistent component is [IndexedAtom.layoutAt](../ATL/Complexity/IndexedAtom.lean), with the original indexed word, row marks and arbitrary report stack. The head starts at i.
- An independent work layer contains q report bits in state order at positions −q through −1. The nonnegative data component starts blank by `vacant`. There is no supplied hit stream, mask vector on a separate track or second copy of the word.
- Two header pins delimit the initial-state index. The selected table has first and exclusive-end markers, including the clock seed at the end. The menu guard is at A−D−1 and the menu stop at A on a separate track. All other scratch follows the exact definition of [input](../ATL/Complexity/StagedPredecessor.lean).

After either answer the head is at A. The indexed component is unchanged at **every integer address**. The report, copied word, table tags and menu boundaries remain. The header pins, clock seed, instruction pins, menu flags, mask, replies and query scratch have been consumed or cleared. Thus the output is **not** the input for another call. The [nextBit](../ATL/Complexity/StagedPredecessor.lean) specialization identifies the answer for X with the corresponding component of the vector required by [CounterCriterion](../ATL/Complexity/CounterCriterion.lean) when the staged report equals the stack top.

## Why the physical connection works

1. [WordStage](../ATL/Complexity/WordStage.lean) pins i and walks left until it sees the last staged report bit. This uses q > 0. Walking right it reads the indexed word through both existing mark layers and fills the empty data component, stopping at the first blank. It rewinds to i and removes its pin.
2. [MaskBoundary](../ATL/Complexity/MaskBoundary.lean) proves that no opcode begins inside the mask. The index and the decoded instruction identify its end. [PinEntry](../ATL/Complexity/PinEntry.lean) skips the tag, marks the last tag bit and the first cell beyond the mask, then finds the header. The [stream and shift](successor-stream.md) preserve those pins.
3. [MaskCopy](../ATL/Complexity/MaskCopy.lean) consumes the actual mask right to left. At each round the cursor marks one source cell. The control carries its Boolean to A, walks right to the first free destination, appends, returns to A and searches right for the cursor. This extra return handles overlap. Searching for the cursor directly from the destination would assume it lies on a particular side. A false bit occupies a full cell.
4. [WindowAddress](../ATL/Complexity/WindowAddress.lean) locates the unary menus in the actual word. [MenuWindow](../ATL/Complexity/MenuWindow.lean) marks exactly this interval, finishing at A−1. [QueryView.frame](../ATL/Complexity/QueryView.lean) proves pointwise equality with the translated [FrameQuery](predecessor-machine.md) input, including both guards and stops, a vacant second menu, the reversed mask, every hit and blank padding.
5. [TrackProduct](../ATL/Complexity/TrackProduct.lean) exchanges blank with the symbol given by this projection in each cell. The exchange is its own inverse. A blank scratch layer therefore represents the prepared input. Each simulated transition reads and writes a single finite symbol, preserving the passive cell. Restoring the virtual input restores blank scratch. The simulation also preserves the head and the number of live ticks.
6. [QueryCleanup](../ATL/Complexity/QueryCleanup.lean) finds the first cell where **both** streams are vacant and erases backwards. Stopping at the shorter stream could leave data behind. [BooleanLink](../ATL/Complexity/BooleanLink.lean) retains the answer on both cleanup paths.

## Accounting

The bounds below refer to live one-tape ticks. Only the last line is the overall bound. The fixed product alphabet is deliberately large. There is no claim of alphabet optimality.

| Operation | Exact ticks or upper bound |
|---|---:|
| Stage word and return | 2N+3 |
| Set mask pins and enter header | ≤ 2N+1 |
| Generate and shift replies | ≤ 22(N+2)³ |
| Copy mask and consume pins | ≤ 5(N+2)² |
| Expose and hide unary menu | 4D+5 |
| Simulate the prepared query | ≤ 21(N+2)³ |
| Clear the two streams | 2 max(k,E)+3 |
| Entire staged call | ≤ 49(N+2)³ |

For F = i+2 and S = F−A, the mask cost is exactly (S+k+2) + k(2(S+k)+3) + (S+1). The source is one cell nearer on each round and the destination is one cell farther. The product uses (864+3)(3+3) = 5,202 work symbols internally, then (5,202+3)(72+3) = 390,375 for the query, then (45+3)(390,375+3) = 18,738,144 with the persistent index. Each factor adds the two input symbols and blank. The [diagnostic](../checks/StagedPredecessor.lean) checks the type `Machine 477 18738144`.

## Remaining obligations

This is a local implementation lemma for MC-006. [AHK02, Theorem 5.2](../BIBLIOGRAPHY.md#ahk02) and [LMO08, §3.1](../BIBLIOGRAPHY.md#lmo08) concern the complete model-checking problem. This construction alone proves neither the whole-word upper bound nor the indexed O(mℓ) target. The subsequent [restoring query](restoring-query.md) stages the report and boundary markers and recycles the workspace. It supplies separate descending row selection calls. The [region machine](region-decision.md) now supplies simultaneous replacement, X decision and local temporal iteration. Strong U preparation and full dispatch remain open. The indexed stack representation must be integrated with the larger alphabet and charged throughout.

## Reproducing the native diagnostic

The [checkpoint](../PROGRESS.md#staged-predecessor-checkpoint) gives the interpreted command. For the native run, start at the repository root with the pinned toolchain on PATH after a clean `lake build`. The library build emits C for these imports. The diagnostic has a separate main function. Compile its transitive project imports once each. The executable is only an experimental check.

```sh
set -eu
out=$(mktemp -d)
lake env lean -c "$out/check.c" checks/StagedPredecessor.lean
python3 - <<'PY' > "$out/modules"
from pathlib import Path
import re
seen = set()
def visit(name):
    if name in seen:
        return
    seen.add(name)
    stem = name.replace('.', '/')
    for dep in re.findall(r'^import (ATL\.[A-Za-z0-9.]+)', Path(stem + '.lean').read_text(), re.M):
        visit(dep)
    print(stem)
visit('ATL.Complexity.StagedPredecessor')
PY
while read -r m; do
  leanc -O0 -c ".lake/build/ir/$m.c" -o "$out/$(echo "$m" | tr / _).o"
done < "$out/modules"
leanc -O1 -o "$out/test" "$out/check.c" "$out"/*.o
"$out/test"
```
