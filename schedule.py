"""Construct a telephone broadcast. Vertices are numbered 0,...,n-1.
The input graph is a sequence of iterables of neighbors.
Each returned round is a list of directed (caller, receiver) pairs.
"""
from collections import deque, defaultdict


def graph_from_edges(n, edges):
    if type(n) is not int or n < 2:
        raise ValueError("require order >= 2")
    adj = [set() for _ in range(n)]
    for a, b in edges:
        if (type(a) is not int or type(b) is not int
                or not (0 <= a < n and 0 <= b < n and a != b)
                or b in adj[a]):
            raise ValueError("invalid edge")
        adj[a].add(b)
        adj[b].add(a)
    return adj


def schedule(adj, source):
    g = []
    for row in adj:
        nbrs = set()
        for v in row:
            if type(v) is not int or v in nbrs:
                raise ValueError("invalid or repeated neighbor")
            nbrs.add(v)
        g.append(nbrs)
    n = len(g)
    if n < 2 or type(source) is not int or not 0 <= source < n:
        raise ValueError("require n >= 2 and a vertex as source")
    if any(v == u or not 0 <= v < n or u not in g[v]
           for u in range(n) for v in g[u]):
        raise ValueError("require an undirected simple graph")

    # Breadth-first tree with a path to one farthest vertex.
    depth = [-1] * n
    depth[source] = 0
    parent = [-1] * n
    queue = deque([source])
    while queue:
        u = queue.popleft()
        for v in sorted(g[u]):
            if depth[v] < 0:
                depth[v] = depth[u] + 1
                parent[v] = u
                queue.append(v)
    if min(depth) < 0:
        raise ValueError("graph must be connected")
    D = min(map(len, g)) + 1
    if D <= 3:
        return [[(parent[v], v)] for v in sorted(range(n), key=depth.__getitem__)
                if v != source]

    end = depth.index(max(depth))
    h = depth[end]
    path = []
    u = end
    while u != -1:
        path.append(u)
        u = parent[u]
    centers = path[::-1][::3]
    m, p = D // 2, D - D // 2
    live = set(range(n)).difference(centers)
    local_count = [0] * len(centers)
    external = []
    slow = defaultdict(list)
    # Each singleton records the latest finish among the trees before it.
    singles = []
    order = []
    latest = 0
    while live:
        a = min(live, key=lambda v: (len(g[v] & live), v))
        if len(g[a] & live) < m - 1:
            singles.append((len(order), latest))
            order.append(a)
            live.remove(a)
            continue

        for i, center in enumerate(centers):
            if g[center] & live:
                root = min(g[center] & live)
                local_count[i] += 1
                time = 3 * i + 1 + local_count[i]
                slow[time].append((center, root))
                break
        else:
            root = a
            external.append(root)
            time = h + 1

        block = [root]
        live.remove(root)
        while len(block) < m:
            time += 1
            for v in block[:]:
                w = min(live & g[v])
                slow[time].append((v, w))
                live.remove(w)
                block.append(w)
                if len(block) == m:
                    break
        order.extend(block)
        latest = max(latest, time)

    # The first batch may be short. Assign the most constrained callers first.
    prev = 0
    pos = 0
    while pos < len(singles):
        size = (len(singles) - pos - 1) % p + 1
        batch = singles[pos:pos + size]
        prev = max(prev, batch[-1][1]) + 1
        excluded = {order[j] for j, _ in batch}
        for j, _ in reversed(batch):
            dest = order[j]
            caller = min((set(order[:j]) & g[dest]) - excluded)
            slow[prev].append((caller, dest))
            excluded.add(caller)
        pos += size

    # Trace requested paths up the BFS tree and split each level into matchings.
    branches = defaultdict(lambda: defaultdict(list))
    used = {source}
    for v in [end] + external:
        while v not in used:
            used.add(v)
            branches[depth[v]][parent[v]].append(v)
            v = parent[v]

    answer = []
    informed = {source}
    for t in range(1, max(h, max(slow, default=0)) + 1):
        fast = branches[t]
        for j in range(max([1] + [len(row) for row in fast.values()])):
            proposals = [(v, row[j]) for v, row in fast.items() if j < len(row)]
            if j == 0:
                proposals.extend(slow[t])
            calls = [(v, w) for v, w in proposals if w not in informed]
            if calls:
                answer.append(calls)
            informed.update(w for v, w in calls)
    return answer


if __name__ == "__main__":
    import json
    import sys
    obj = json.load(sys.stdin)
    print(json.dumps(schedule(graph_from_edges(obj["n"], obj["edges"]), obj["source"])))
