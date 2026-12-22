"""Minimum cuts of small graphs with integer weights, standard library only.

mincut(n, edges, inside, outside) returns (value, smallest, largest): the minimum weight of a cut that has the vertices `inside`
on one side and `outside` on the other, and the smallest and the largest set that attains it.
The answer checks itself: before returning, the flow is tested for capacity and conservation, and its value is compared with
the weight of the returned cuts. A flow and a cut of equal value prove each other optimal, so a mistake in the search cannot
produce a wrong value."""
import sys
from collections import deque
if not __debug__: sys.exit('the checks are assert statements: do not run with python -O')

def mincut(n, edges, inside, outside):
    inside, outside = set(inside), set(outside)
    assert inside and outside and not inside & outside
    cap = [dict() for _ in range(n)]
    for u, v, w in edges:
        assert type(w) is int and w >= 0 and 0 <= u < n and 0 <= v < n and u != v
        cap[u][v] = cap[u].get(v, 0) + w; cap[v][u] = cap[v].get(u, 0) + w
    flow = [dict.fromkeys(c, 0) for c in cap]
    def reach(start, forward):                       # vertices reachable in the residual graph
        par = {s: None for s in start}; todo = deque(start)
        while todo:
            u = todo.popleft()
            for v in cap[u]:
                res = cap[u][v] - flow[u][v] if forward else cap[v][u] - flow[v][u]
                if v not in par and res > 0: par[v] = u; todo.append(v)
        return par
    value = 0
    while True:
        par = reach(sorted(inside), True); hit = next((t for t in sorted(outside) if t in par), None)
        if hit is None: break
        path = []; v = hit
        while par[v] is not None: path.append((par[v], v)); v = par[v]
        d = min(cap[u][v] - flow[u][v] for u, v in path)
        for u, v in path: flow[u][v] += d; flow[v][u] -= d
        value += d
    for u in range(n):
        assert all(flow[u][v] <= cap[u][v] and flow[u][v] == -flow[v][u] for v in cap[u])
        if u not in inside and u not in outside: assert sum(flow[u].values()) == 0
    assert value == sum(sum(flow[u].values()) for u in inside)
    small = set(par); large = set(range(n)) - set(reach(sorted(outside), False))
    for U in (small, large):
        assert inside <= U and not U & outside
        assert value == sum(w for u, v, w in edges if (u in U) != (v in U))
    return value, small, large

def entropies(n, edges, term):                       # term: vertices of the parties, the purifier last; index = sum of 2^k
    N = len(term) - 1; out = [0]
    for m in range(1, 1 << N):
        out.append(mincut(n, edges, [term[k] for k in range(N) if m >> k & 1],
                          [term[k] for k in range(N + 1) if k == N or not m >> k & 1])[0])
    return out

def bell_ab(N): return [(m & 1) ^ (m >> 1 & 1) for m in range(1 << N)]
def index(region, parties):                          # region as a string of party letters; the purifier is the last letter
    s = set(region); assert s <= set(parties)
    if parties[-1] in s: s = set(parties) - s
    return sum(1 << parties.index(p) for p in s)
