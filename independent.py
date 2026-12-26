"""Independent small-instance solver and certificate audit. Standard library only."""
from itertools import combinations, permutations, product, chain
from pathlib import Path
import json


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def bits(integer):
    while integer:
        low = integer & -integer
        yield low.bit_length() - 1
        integer ^= low


def connected(rows):
    reached, old = 1, 0
    while reached != old:
        old = reached
        for u in bits(old):
            reached |= rows[u]
    return reached == (1 << len(rows)) - 1


def graph(order, pairs):
    require(type(order) is int and order >= 2, "invalid order")
    rows = [0] * order
    for u, v in pairs:
        require(type(u) is type(v) is int and 0 <= u < order and
                0 <= v < order and u != v, "invalid edge")
        require((rows[u] >> v) & 1 == 0, "repeated edge")
        rows[u] |= 1 << v
        rows[v] |= 1 << u
    return tuple(rows)


def limit(rows):
    d = min(map(int.bit_count, rows))
    require(d > 0, "zero degree")
    # The least exponent with 2**exponent >= d.
    return divmod(len(rows) * 3, d + 1)[0] + (d - 1).bit_length()


def certificate(rows, origin, rounds):
    """Audit a time-labelled tree, without running a broadcast simulation."""
    vertices = range(len(rows))
    require(type(origin) is int and origin in vertices, "origin")
    require(type(rounds) is list and len(rounds) <= limit(rows), "deadline")
    birth = {origin: 0}
    uses = set()
    for time, slot in enumerate(rounds, 1):
        require(type(slot) is list and slot, "empty or invalid round")
        for pair in slot:
            require(type(pair) in (list, tuple) and len(pair) == 2, "call")
            a, b = pair
            require(type(a) is type(b) is int and a in vertices and
                    b in vertices and (rows[a] >> b) & 1, "nonedge")
            require((a, time) not in uses and b not in birth, "duplicate")
            birth[b] = time
            uses.add((a, time))
    require(len(birth) == len(rows), "missing vertex")
    require(all(birth[a] < t for a, t in uses), "premature call")
    return tuple(birth[v] for v in vertices)


def optimal(rows):
    """Minimum remaining duration from every nonempty informed subset."""
    all_in = (1 << len(rows)) - 1
    cost = [len(rows)] * all_in + [0]
    for old in range(all_in - 1, 0, -1):
        # Extend a matching one eligible caller at a time, including idle.
        possible = {old}
        for caller in bits(old):
            possible |= {state | (1 << target) for state in possible
                         for target in bits(rows[caller] & ~state)}
        possible.remove(old)
        cost[old] = 1 + min(map(cost.__getitem__, possible))
    return tuple(cost[1 << i] for i in range(len(rows)))


def labelled(n):
    edges = tuple(combinations(range(n), 2))
    for mask in range(1 << len(edges)):
        rows = graph(n, (edges[i] for i in bits(mask)))
        if connected(rows):
            yield rows


def canonical(rows):
    # A degree and multiset of neighbor degrees classify vertices invariantly.
    # Minimize the upper triangle over every tie. Twins can be interchanged.
    degrees = tuple(map(int.bit_count, rows))
    cells = {}
    for v, neighbors in enumerate(rows):
        fingerprint = (degrees[v], tuple(sorted(degrees[u] for u in bits(neighbors))))
        cells.setdefault(fingerprint, []).append(v)
    choices = []
    for key in sorted(cells):
        group = cells[key]
        twins = all((rows[a] ^ rows[b]) & ~((1 << a) | (1 << b)) == 0
                    for a, b in combinations(group, 2))
        choices.append([group] if twins else permutations(group))
    return min(bytes((rows[a] >> b) & 1
                     for a, b in combinations(chain.from_iterable(p), 2))
               for p in product(*choices))


def extend(representatives):
    # Every connected graph of order >= 2 has a spanning-tree leaf whose
    # removal preserves connectivity. Reinsert it with any nonempty neighbor set.
    out = {}
    for rows in representatives:
        flag = 1 << len(rows)
        for neighbors in range(1, flag):
            larger = tuple(row | (flag if neighbors >> i & 1 else 0)
                           for i, row in enumerate(rows)) + (neighbors,)
            out.setdefault(canonical(larger), larger)
    return out.values()


def example():
    here = Path(__file__).resolve().parent
    item = json.loads((here / "example.json").read_text())
    rounds = json.loads((here / "calls.json").read_text())
    rows = graph(item["n"], item["edges"])
    require(item["source"] == 0 and len(rows) == 13 and connected(rows)
            and min(map(int.bit_count, rows)) == 3 and limit(rows) == 11,
            "example parameters")
    birth = certificate(rows, 0, rounds)
    require(birth == (0, 1, 4, 7, 3, 4, 5, 2, 3, 6, 8, 7, 9), "example times")
    short = [[(0, 1)], [(0, 7), (1, 4)], [(0, 2), (1, 10), (4, 5), (7, 8)],
             [(7, 6), (8, 3), (10, 9), (5, 11), (4, 12)]]
    certificate(rows, 0, short)
    optima = optimal(rows)
    require(optima == (4,) * 13, "example optimum")
    print("example reception times", birth, "optima by source", optima)
    for wrong in (rounds[:-1], rounds + [[]],
                  [[[0, 1], [1, 4]], [[0, 7], [7, 8]]] + rounds[3:],
                  [[[0, 1], [0, 7]]] + rounds[2:], rounds + [[[0, 1]]],
                  rounds[:-1] + [[[0, 12]]], rounds[:-1] + [[[3, True]]]):
        try:
            certificate(rows, 0, wrong)
        except ValueError:
            continue
        raise ValueError("accepted a bad certificate")


def rounding():
    # Round up using negative floor division, then check by multiplication.
    tested = 0
    for degree in range(3, 513):
        width = degree + 1
        half = width >> 1
        require((degree - 1).bit_length() == 1 + (half - 1).bit_length(),
                "log rounding")
        for rest in range(24 * width + 1):
            x = width + rest
            a = -((1 - x) // half)
            b = -(-rest // half)
            require(width * a <= 3 * x and width * (b - 1) <= 3 * rest,
                    (degree, x, a, b))
            tested += 1
    print("rounding cases", tested)


def exhaustive():
    representatives = [(0,)]
    for n, count in enumerate((1, 4, 38, 728, 26704, 853, 11117), 2):
        representatives = extend(representatives)
        cases = labelled(n) if n <= 6 else representatives
        checked = 0
        slack = n * 3
        for rows in cases:
            times = optimal(rows)
            slack = min(slack, limit(rows) - max(times))
            require(slack >= 0, (rows, times))
            checked += 1
        require(checked == count, (checked, count))
        print("order", n, "labelled" if n <= 6 else "up to isomorphism",
              checked, "sources", n * checked, "minimum slack", slack)


if __name__ == "__main__":
    example()
    rounding()
    exhaustive()
