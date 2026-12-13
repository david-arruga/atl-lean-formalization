# Finite checks for effectivity and circuit reductions

[Effectivity](effectivity.md) · [Machine reductions](machine-reductions.md)

The following independent Python 3.10+ snippets run with the standard library and assertions enabled. They test mathematical descriptions on finite inputs. They do not execute external Lean compilers, validate serialized formulas or replace a proof.

## Coalition powers and temporal schemes

There are four upward-closed families on two outcomes containing the full set and excluding the empty set. Enumerate their assignments to all four coalitions of two players. Eleven assignments satisfy the remaining playability laws. For each, construct the voting game from the [representation argument](effectivity.md#a-direct-construction-for-the-converse) and recompute all its coalition powers by quantifying over completions. A preferred outcome is represented by its singleton bit. If the preferred bit is unavailable, the nonempty residual set here must be a singleton.

Then allow the effectivity function to vary independently at the two states. Check the [guarded induction schemes](effectivity.md#the-localization-lemma) on every frame, coalition and assignment of regions to the schematic parameters. The output lists local functions, frames, greatest-fixed-point checks and least-fixed-point checks.

```text
11 121 7744 30976
```

```python
from itertools import product

# Subsets of the two states and of the two players use two-bit masks.
subsets = range(4)
full = 3
def included(x, y):
    return (x & y) == x

families = [{3} | {s for s in (1, 2) if s & bits} for bits in subsets]

def playable(e):
    return (all((3 ^ x) in e[0] or x in e[3] for x in subsets)
            and all((x & y) in e[c | d]
                    for c, d in product(subsets, repeat=2) if not c & d
                    for x in e[c] for y in e[d]))

laws = [e for e in product(families, repeat=4) if playable(e)]

def realize(e):
    carrier = min(e[0], key=int.bit_count)
    assert all(included(carrier, x) for x in e[0])
    def actions(i):
        proposals = [(0, 3)] + [(c, x) for c in subsets if c & (1 << i)
                               for x in e[c]]
        return list(product(proposals, range(2), (1, 2)))
    def outcome(a, b):
        remaining = carrier
        for c, x in (a[0], b[0]):
            if c and all(not (c & (1 << i)) or v[0] == (c, x)
                         for i, v in enumerate((a, b))):
                remaining &= x
        assert remaining
        preferred = (a, b)[(a[1] + b[1]) % 2][2]
        return preferred if remaining & preferred else remaining
    table = {(a, b): outcome(a, b) for a, b in product(actions(0), actions(1))}
    for c in subsets:
        images = {}
        for profile, result in table.items():
            proposal = tuple(profile[i] for i in range(2) if c & (1 << i))
            images[proposal] = images.get(proposal, 0) | result
        assert e[c] == {y for y in subsets if any(included(x, y) for x in images.values())}

for e in laws:
    realize(e)

def fixed(f, x):
    while True:
        y = f(x)
        if y == x:
            return x
        x = y

def implies(x, y):
    return (full ^ x) | y

gfp_checks = lfp_checks = 0
for frame in product(laws, repeat=2):
    def pre(c, x):
        return sum(1 << i for i in range(2) if x in frame[i][c])
    def globally(c, x):
        return fixed(lambda y: x & pre(c, y), full)
    for c, p, theta in product(subsets, repeat=3):
        premise = implies(theta, p & pre(c, theta))
        result = implies(theta, globally(c, p))
        assert included(globally(0, premise), globally(0, result))
        gfp_checks += 1
        for q in subsets:
            def step(y):
                return q | (p & pre(c, y))
            premise = implies(step(theta), theta)
            result = implies(fixed(step, 0), theta)
            assert included(globally(0, premise), globally(0, result))
            lfp_checks += 1
print(len(laws), len(laws)**2, gfp_checks, lfp_checks)
```

## Acyclic circuits and a cyclic control case

Use four gate types with one-bit addresses. Types 0, 1 and 3 are scalar. Type 2 needs both ports. Every route can be absent or have one of three nonempty source domains and either bit permutation. The four choices of seed set give $4\cdot 7^4=9604$ descriptions.

Compare all addressed nodes by three procedures. The first computes least truth along forward wires. The second starts from every node and repeatedly removes nodes failing the proposed local predecessor conditions, after projecting away incoming tags. Private copies can carry different tags. The third computes reachability in the game with a universal port choice followed by an existential wire choice. Seeds count as immediate wins and OR positions without moves lose. These base cases implement the same values as the explicit sinks of the [game construction](machine-reductions.md#mc-007-via-the-same-semantic-compiler).

All three agree in the acyclic family. An additional unseeded scalar self-loop deliberately separates the second calculation from the other two. Thus the global rule test would give a false positive without a rank argument or a separate progress condition. The output excludes this control case.

```text
9604
```

```python
from itertools import product

# Each variant is absent or has a nonempty one-bit domain and a flip bit.
variants = [None] + list(product((1, 2, 3), (0, 1)))
routes = [(0, 1, 0), (0, 2, 0), (1, 2, 1), (2, 3, 0)]
nodes = set(product(range(4), range(2)))

def seeds(mask):
    return {(0, a) for a in range(2) if mask & (1 << a)}

def forward(edges, mask):
    wires = []
    for (s, t, port), (domain, flip) in edges:
        for a in range(2):
            if domain & (1 << a):
                wires.append(((s, a), (t, a ^ flip), port))
    good = seeds(mask)
    while True:
        expanded = set(good)
        for v in nodes:
            ports = {p for u, w, p in wires if v == w and u in good}
            if (ports == {0, 1} if v[0] == 2 else bool(ports)):
                expanded.add(v)
        if expanded == good:
            return good
        good = expanded

def backward(edges, mask):
    # After projecting away the incoming tag, an EX obligation can use
    # a private copy of any surviving node with the specified source bits.
    live = nodes.copy()
    while True:
        keep = seeds(mask)
        for t, target in live:
            def port_ok(port):
                for (s, dest, p), (domain, flip) in edges:
                    if dest == t and (port is None or p == port):
                        source = 1 - target if flip else target
                        if domain & (1 << source) and (s, source) in live:
                            return True
                return False
            if (port_ok(0) and port_ok(1) if t == 2 else port_ok(None)):
                keep.add((t, target))
        if keep == live:
            return live
        live = keep

def arena(edges, mask):
    # A finite reachability game, evaluated by least attractor.
    # Positions are triples (gate, address, phase), phase -1 for a gate.
    choices = {(g, a, -1): set() for g, a in nodes}
    for a in range(2):
        for port in range(2):
            choices[2, a, -1].add((2, a, port))
            choices[2, a, port] = set()
    for (s, t, p), (domain, flip) in edges:
        for x in range(2):
            if domain & (1 << x):
                choices[t, x ^ flip, p if t == 2 else -1].add((s, x, -1))
    won = {(g, a, -1) for g, a in seeds(mask)}
    while True:
        old = won.copy()
        for v, successors in choices.items():
            universal = v[0] == 2 and v[2] == -1
            if (successors <= old if universal else bool(old & successors)):
                won.add(v)
        if won == old:
            return {(g, a) for g, a, phase in won if phase == -1}

cases = 0
for rules in product(variants, repeat=4):
    edges = [(e, r) for e, r in zip(routes, rules) if r is not None]
    for mask in range(4):
        assert forward(edges, mask) == backward(edges, mask) == arena(edges, mask)
        cases += 1
cycle = [((3, 3, 0), (3, 0))]
assert forward(cycle, 0) == arena(cycle, 0) == set()
assert backward(cycle, 0) == {(3, 0), (3, 1)}
print(cases)
```
