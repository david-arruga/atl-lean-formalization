# Finite checks for the third literature review

Run the following block with Python 3.10 or later, with assertions enabled. It uses only the standard library. The output of the reviewed run is shown below. These are finite calculations independent of the Lean evaluator. The checks look for mistakes in the proposed arguments. They cannot establish the universal statements.

| Check | Domain and expected result |
|---|---|
| [CGS to ATS](model-representations.md#cgs-to-ats-with-coverage-of-every-state) | All 676 indexed transition tables on two states with two players and one or two actions independently at each state and player. Labels are immaterial and copied by projection. Arrival records alone miss 32 original states across these tables. With start copies all 74,112 comparisons of projected successor sets agree. |
| [Fixed coalition](model-representations.md#which-coalitions-must-be-matched) | The two given matrices match rows in both directions. Only the left matrix has an all-true column. The absorbing states are compared by their labels. |
| [Safety](mechanization-review.md#two-statements-to-check-before-transfer) | In the three-state example the root wins each premise and loses the conclusion. |
| [One-letter markers](fragment-reductions.md#one-letter-for-the-hardness-reduction) | Nine serial two-state graphs, 16 valuations of two source letters and four test regions. For all 576 combinations the marker and guarded AX and AG checks pass. |
| [Plans](fragment-reductions.md#decoding-an-arbitrary-satisfying-game) | All 256 binary-action tables on two states, four coalitions and four endpoint sets. In all 4,096 cases the two-round normal form and the iterated predecessor agree at both roots. This checks the plan lemma at depth two only. |
| [Fixed points](fragment-reductions.md#decoding-an-arbitrary-satisfying-game) | For five phases repeating the same binary table, check the boundary projection of strategic G and U against the five-step predecessor. There are 20,480 tests over all 256 tables, four coalitions and all four safety predicates or 16 guard and goal pairs. The phases are supplied directly, independently of any marker formula. |

A partial proposal in the first loop is enumerated through its full extensions, so some proposals are counted more than once. The plan test gives each player one initial choice and one response for each possible observed next state.

```text
676 32 74112
576
4096
20480
```

```python
from itertools import product

states = range(2)
players = range(2)

def rows():
    for shape in product((1, 2), repeat=2):
        moves = list(product(*(range(d) for d in shape)))
        for values in product(states, repeat=len(moves)):
            yield dict(zip(moves, values))

def outcomes(row, mask, proposal):
    return {t for m, t in row.items()
            if all(m[i] == proposal[i] for i in players if mask & (1 << i))}

tables = missing = checks = 0
for game in product(list(rows()), repeat=2):
    tables += 1
    incoming = {(s, m): t for s in states for m, t in game[s].items()}
    missing += len(set(states) - set(incoming.values()))
    projection = {**incoming, **{("start", s): s for s in states}}
    assert set(projection.values()) == set(states)
    for copy, s in projection.items():
        choices = [{a: {(s, v) for v in game[s] if v[i] == a}
                    for a in {m[i] for m in game[s]}} for i in players]
        translated = {}
        for m in product(*choices):
            intersection = choices[0][m[0]] & choices[1][m[1]]
            assert intersection == {(s, m)}
            translated[m] = projection[next(iter(intersection))]
        assert translated.keys() == game[s].keys()
        for mask in range(4):
            for m in game[s]:
                assert outcomes(translated, mask, m) == outcomes(game[s], mask, m)
                checks += 1
print(tables, missing, checks)

# The two fixed-coalition games have different column powers.
left = ((1, 0), (1, 0))
right = ((1, 0), (0, 1))

def matches(x, y):
    return all(any(set(v) <= set(u) for v in y) for u in x)

def column_forces_p(x):
    return any(all(column) for column in zip(*x))

assert matches(left, right) and matches(right, left)
assert column_forces_p(left) and not column_forces_p(right)

# Three-state safety test. At the root one player chooses a sink.
def safety(region):
    current = set(region)
    while True:
        smaller = {s for s in current if ({1, 2} if s == 0 else {s}) & current}
        if smaller == current:
            return current
        current = smaller

phi, psi = {0, 1}, {0}
assert 0 in safety(({0, 1, 2} - phi) | psi) & safety(phi)
assert 0 not in safety(psi)

# Two atoms on every serial graph with two states.
def ax(edges, region):
    return {s for s, ts in edges.items() if ts <= region}

def ag(edges, region):
    while True:
        smaller = region & ax(edges, region)
        if smaller == region:
            return region
        region = smaller

def subsets():
    return [{i for i in states if m & (1 << i)} for m in range(4)]

original = set(states)
graph_tests = 0
for ends in product(subsets()[1:], repeat=2):
    graph = dict(enumerate(ends))
    for labels in product(subsets(), repeat=2):
        expanded = {s: set(ts) for s, ts in graph.items()}
        b = set(original)
        for i, label in enumerate(labels, 1):
            for s in label:
                first = len(expanded)
                expanded[s].add(first)
                for j in range(first, first + i + 2):
                    expanded[j] = {min(j + 1, first + i + 1)}
                b.add(first + i)
        universe = set(expanded)
        def ex(region):
            return universe - ax(expanded, universe - region)
        h = b & ex(b)
        assert h == original and universe - h <= ax(expanded, universe - h)
        marker = b - h
        for label in labels:
            marker = (universe - b) & ax(expanded, marker)
            assert h & ex(marker) == label
        for region in subsets():
            guarded = (universe - h) | region
            assert h & ax(expanded, guarded) == ax(graph, region)
            assert h & ag(expanded, guarded) == ag(graph, region)
            graph_tests += 1
print(graph_tests)

# Independent two-round plan test. Both agents have two actions everywhere.
plans = list(product(states, repeat=3))  # initial action, then action at 0 and 1

def pre(game, mask, region):
    wins = set()
    for s, row in game.items():
        images = {}
        for m, t in row.items():
            proposal = tuple(m[i] for i in players if mask & (1 << i))
            images.setdefault(proposal, set()).add(t)
        if any(image <= region for image in images.values()):
            wins.add(s)
    return wins

plan_tests = 0
pairs = list(product(states, repeat=2))
binary_rows = [dict(zip(pairs, v)) for v in product(states, repeat=4)]
for row_pair in product(binary_rows, repeat=2):
    game = dict(enumerate(row_pair))
    macro = {s: {} for s in states}
    for s, x, y in product(states, plans, plans):
        t = game[s][x[0], y[0]]
        macro[s][x, y] = game[t][x[1+t], y[1+t]]
    for mask, region in product(range(4), subsets()):
        assert pre(macro, mask, region) == pre(game, mask, pre(game, mask, region))
        plan_tests += 1
print(plan_tests)

# At each phase the same table applies to the two data states.
# Compare the d-step and single-step fixed points at boundaries for d = 5.
def fixed(update, region):
    while True:
        new = update(region)
        if new == region:
            return region
        region = new

block_tests = 0
for row_pair in product(binary_rows, repeat=2):
    game = dict(enumerate(row_pair))
    for mask in range(4):
        pred = {frozenset(y): pre(game, mask, y) for y in subsets()}
        def step(y):
            return pred[frozenset(y)]
        def five(y):
            for _ in range(5):
                y = step(y)
            return y
        for guard, goal in product(subsets(), repeat=2):
            for always in (True, False):
                if always and goal:
                    continue
                def boundary(y):
                    return guard & y if always else goal | (guard & y)
                def update(v):
                    return (boundary(step(v[1])), step(v[2]), step(v[3]),
                            step(v[4]), step(v[0]))
                seed = original if always else set()
                expanded = fixed(update, (seed,) * 5)
                compressed = fixed(lambda y: boundary(five(y)), seed)
                assert expanded[0] == compressed
                block_tests += 1
print(block_tests)
```
