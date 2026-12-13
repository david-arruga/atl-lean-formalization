# Finite checks for the review synthesis

[Roadmap](../ROADMAP.md) · [Model checking](model-checking-plan.md) · [Machine reductions](machine-choice.md)

Run each Python 3 block independently with assertions enabled. The expected output precedes each block. These checks test parts of proposed constructions on finite samples. They add no Lean declarations and change no proof status.

## Proposal numbering

For one to five players, take all menu sizes from one to three and all coalition masks. Compare a streaming rank with the lexicographic index of the restricted tuple, including masks with no set bits. Check the multiplicity of each proposal and count digit changes through the final reset. The output counts menu and mask combinations, then full profile occurrences.

```text
9330 271452
```

```python
from itertools import product
from math import prod
from collections import Counter

def stream(radices, members):
    # The last coordinate changes fastest. Ignore forced moves.
    strides = [0] * len(radices)
    size = 1
    active = []
    for i in reversed(range(len(radices))):
        if radices[i] > 1:
            active.append(i)
            if members[i]:
                strides[i] = size
                size *= radices[i]
    digits = [0] * len(radices)
    rank = changes = 0
    for _ in range(prod(radices)):
        yield rank, changes
        for i in active:
            changes += 1
            if digits[i] + 1 < radices[i]:
                digits[i] += 1
                rank += strides[i]
                break
            rank -= digits[i] * strides[i]
            digits[i] = 0
    assert rank == 0 and changes < 2 * prod(radices)

cases = entries = 0
for k in range(1, 6):
    for radices in product(range(1, 4), repeat=k):
        for members in product((False, True), repeat=k):
            ranks = [r for r, _ in stream(radices, members)]
            moves = product(*(range(d) for d in radices))
            projected = [tuple(x for x, ok in zip(move, members) if ok) for move in moves]
            ids = {x: j for j, x in enumerate(sorted(set(projected)))}
            assert ranks == [ids[x] for x in projected]
            assert set(Counter(ranks).values()) == {prod(radices) // len(ids)}
            entries += len(ranks)
            cases += 1
print(cases, entries)
```

The test accesses tuples freely to build its reference result. Its running time says nothing about the cost of the intended indexed algorithm.

## Local computation

Check the three position updates for every address of width one through eight. Then take every binary radius-one local rule and every four-cell initial row. For each of three steps compare direct computation with the existential choice of a triple followed by all three challenges. Independently collect the triples allowed by the three successor addresses. The output counts address tests, then assertions covering both possible values at every position and step.

```text
1530 98304
```

```python
from itertools import product

# Boolean radius-one rules. Position bits are little endian.
def bit(x, j):
    return (x >> j) & 1

def updated(x, delta, width):
    assert delta in (-1, 0, 1)
    carry = delta != 0
    result = 0
    for j in range(width):
        old = bit(x, j)
        result |= (old ^ carry) << j
        carry = carry and old == int(delta == 1)
    return result

updates = 0
for width in range(1, 9):
    for x, delta in product(range(1 << width), (-1, 0, 1)):
        assert updated(x, delta, width) == (x + delta) % (1 << width)
        updates += 1

triples = list(product((0, 1), repeat=3))
roles = (-1, 0, 1)
width = 2
size = 1 << width
checks = 0
for rule in range(256):
    def local(triple):
        a, b, c = triple
        return bit(rule, 4*a + 2*b + c)
    for initial in product((0, 1), repeat=size):
        row = initial
        good = set(enumerate(initial))
        for time in range(1, 4):
            row = tuple(local(tuple(row[(i+h) % size] for h in roles))
                        for i in range(size))
            # The proponent picks a triple. All three challenges must succeed.
            wins = {(i, local(tr)) for i in range(size) for tr in triples
                    if all(((i+h) % size, x) in good for h, x in zip(roles, tr))}
            # Project local CTL tests onto the set of possible successor claims.
            supported = set()
            for i in range(size):
                available = [[x for j, x in good if j == updated(i, h, width)]
                             for h in roles]
                for tr in product(*available):
                    supported.add((i, local(tr)))
            assert wins == supported == set(enumerate(row))
            good = wins
            checks += size * 2  # both possible asserted cell values
print(updates, checks)
```

The second comparison projects the proposed modal constraints onto cell claims. It assumes the predecessor values are already correct. It does not construct or check a CTL formula.

### Tape boundary and halting

For 64 settings of a transition generator and all binary inputs of length zero through four, compare an unbounded tape stored as a dictionary with simultaneous local updates on a ring. The horizon is seven steps and the width is 32. The controls include two halting states. Counters report runs and full configurations compared, including time zero.

```text
1984 15872
```

```python
from itertools import product

# Active controls 0,1. Frozen accepting and rejecting controls 2,3.
# Tape symbols 0,1 and blank 2. Generate deterministic transition tables.
def rule(case, head, symbol):
    choice = (case >> (2 * head + symbol % 2)) & 3
    return (choice, (symbol + head + case) % 3, (case + symbol + head) % 3 - 1)

def local(case, triple):
    symbol = triple[1][0]
    incoming = []
    for offset, (old, head) in zip((-1, 0, 1), triple):
        if head is None:
            continue
        new, written, shift = rule(case, head, old) if head < 2 else (head, old, 0)
        if offset == 0:
            symbol = written
        if offset + shift == 0:
            incoming.append(new)
    assert len(incoming) <= 1
    return symbol, incoming[0] if incoming else None

runs = comparisons = 0
for case in range(64):
    for n in range(5):
        for word in product((0, 1), repeat=n):
            horizon, width = 7, 32
            tape = dict(enumerate(word))
            head, pos = 0, 0
            ring = [(tape.get(i, 2), 0 if i == 0 else None) for i in range(width)]
            for time in range(horizon + 1):
                expected = [(2, None)] * width
                for index, value in tape.items():
                    expected[index % width] = (value, None)
                expected[pos % width] = (tape.get(pos, 2), head)
                assert ring == expected
                comparisons += 1
                if time == horizon:
                    break
                if head < 2:
                    head, tape[pos], shift = rule(case, head, tape.get(pos, 2))
                    pos += shift
                ring = [local(case, [ring[(i+j) % width] for j in (-1, 0, 1)])
                        for i in range(width)]
            runs += 1
print(runs, comparisons)
```

The ring is large enough for these runs. Extending the result to all machines, inputs and clocks requires the [boundary and legality argument](machine-choice.md#one-local-computation-lemma). Neither experiment tests a reduction writer or proves its resource bounds.
