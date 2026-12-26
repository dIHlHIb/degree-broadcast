"""Independent checker of routing witnesses plus deterministic stress tests."""
import itertools
import random
import sys
import json
from pathlib import Path


def verify(n, edges, source, rounds):
    """Use only the input edges and the calls, with integer arithmetic."""
    if (type(n) is not int or n < 2 or type(source) is not int
            or source not in range(n) or type(rounds) is not list):
        raise ValueError("bad input")
    links = set()
    for a, b in edges:
        if (type(a) is not int or type(b) is not int or a not in range(n)
                or b not in range(n) or a == b or (a, b) in links):
            raise ValueError("bad edge")
        links.add((a, b))
        links.add((b, a))
    degrees = [0] * n
    for u, _ in links:
        degrees[u] += 1
    d = min(degrees)
    # For integer k >= 0, k <= ceil(log2 d) iff 2**k < 2*d.
    extra = max(0, len(rounds) - 3 * n // (d + 1))
    if d == 0 or extra > n.bit_length() or (1 << extra) >= 2 * d:
        raise ValueError("isolated vertex or too many rounds")
    know = {source}
    for i, calls in enumerate(rounds, start=1):
        if type(calls) is not list or not calls:
            raise ValueError("a round must be a nonempty list")
        busy = set()
        for u, v in calls:
            if (type(u) is not int or type(v) is not int
                    or (u, v) not in links or u not in know or v in know
                    or u in busy or v in busy):
                raise ValueError(f"invalid call in round {i}: {u} -> {v}")
            busy.update((u, v))
        know |= busy
    if len(know) != n:
        raise ValueError("incomplete broadcast")


def chain(d, k):
    # Layers of cliques with a complete join between consecutive layers.
    sizes = [r for i in range(k)
             for r in (1, d if i in (0, k - 1) else d - 1, 1)]
    layers = [i for i, count in enumerate(sizes) for _ in range(count)]
    return len(layers), [(u, v) for u in range(len(layers)) for v in range(u)
                         if layers[u] - layers[v] <= 1]


def tests():
    from schedule import graph_from_edges, schedule
    import independent

    def trial(n, pairs, sources):
        graph = graph_from_edges(n, pairs)
        rows = independent.graph(n, pairs)
        for s in sources:
            result = schedule(graph, s)
            verify(n, pairs, s, result)
            independent.certificate(rows, s, result)

    base = Path(__file__).resolve().parent
    item = json.loads((base / "example.json").read_text(encoding="utf-8"))
    witness = json.loads((base / "calls.json").read_text(encoding="utf-8"))
    verify(item["n"], item["edges"], item["source"], witness)
    made = schedule(graph_from_edges(item["n"], item["edges"]), item["source"])
    if witness != json.loads(json.dumps(made)) or len(made) != 9:
        raise RuntimeError("example changed")
    print("Paper example: 9 rounds, upper bound 11")

    # Singleton 5 precedes the block (9,10), singleton 11 follows it.
    pairs = [(0, 1), (0, 2), (0, 4), (0, 8), (0, 12), (1, 2), (1, 7), (1, 9),
             (2, 3), (2, 5), (2, 6), (2, 8), (2, 9), (3, 4), (3, 9), (3, 10),
             (4, 5), (4, 8), (4, 9), (4, 12), (5, 6), (5, 7), (6, 7), (6, 9),
             (6, 12), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11),
             (10, 11), (10, 12), (11, 12)]
    made = schedule(graph_from_edges(13, pairs), 0)
    verify(13, pairs, 0, made)
    independent.certificate(independent.graph(13, pairs), 0, made)
    if set(made[-1]) != {(9, 11), (2, 5)}:
        raise RuntimeError("interleaved batch changed")

    count = cases = 0
    for n in range(2, 7):
        all_edges = list(itertools.combinations(range(n), 2))
        for mask in range(1 << len(all_edges)):
            if mask.bit_count() < n - 1:
                continue
            pairs = [uv for i, uv in enumerate(all_edges) if mask >> i & 1]
            component = {0}
            while True:
                old = len(component)
                for u, v in pairs:
                    if u in component or v in component:
                        component.update((u, v))
                if len(component) == old:
                    break
            if old == n:
                trial(n, pairs, range(n))
                count += 1
                cases += n
    print(f"Connected labeled graphs of orders 2 through 6: {count}, schedules: {cases}")

    rng = random.Random(72813)
    stress = 0
    for d in range(3, 26):
        for k in (2, 3, 6, 9):
            n, pairs = chain(d, k)
            trial(n, pairs, (0, n // 2, n - 1))
            stress += 3
            # Clique clusters attached to a common hub by one edge per cluster.
            n = k * (d + 1) + 1
            pairs = []
            for j in range(1, n, d + 1):
                pairs.extend(itertools.combinations(range(j, j + d + 1), 2))
                pairs.append((0, j))
            trial(n, pairs, (1, 2))
            stress += 2
    for _ in range(350):
        n = rng.randrange(8, 91)
        prob = rng.uniform(0.15, 0.98)
        pairs = [(u, v) for u in range(n) for v in range(u)
                 if u == v + 1 or rng.random() < prob]
        trial(n, pairs, [rng.randrange(n)])
        stress += 1
    print(f"Chain, cluster and random schedules: {stress}")

    # Each corrupted witness violates a different feasibility condition.
    for bad in ([[[0, 1], [1, 2]]], [[[0, 1], [0, 2]]], [[[0, 2]]],
                [[[0, 1]], [[1, 0]]], [[[0, 1]]], [[]] * 10 + [[[0, 1]], [[1, 2]]]):
        try:
            verify(3, [(0, 1), (1, 2)], 0, bad)
        except ValueError:
            continue
        raise RuntimeError("accepted a malformed schedule")
    # Small integer sweep for both ceiling estimates. No floating-point logs.
    for d in range(3, 256):
        D = d + 1
        m = D // 2
        for x in range(D, 25 * D + 1):
            if (x - 1 + m - 1) // m > 3 * x // D:
                raise RuntimeError("local estimate")
            y = x - D
            if (y + m - 1) // m > 1 + 3 * y // D:
                raise RuntimeError("external estimate")
    for n, edges, origin in ((2, [(0, 1), (1, 0)], 0),
                             (2, [(0, True)], 0), (2, [(0, 1)], False)):
        for operation in (lambda: schedule(graph_from_edges(n, edges), origin),
                          lambda: verify(n, edges, origin, [[[0, 1]]])):
            try:
                operation()
            except ValueError:
                continue
            raise RuntimeError("accepted malformed input")
    independent.example()
    independent.rounding()
    independent.exhaustive()
    print("All checks passed.")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        tests()
    else:
        with open(sys.argv[1], encoding="utf-8") as f:
            item = json.load(f)
        verify(item["n"], item["edges"], item["source"], json.load(sys.stdin))
        print("Valid broadcast within the bound.")
