"""Finite check for the inequality R(G)^2 >= n-1+lambda_2(G) (connected graphs, R = Randic index).   Needs networkx and numpy.
Run:  python3 randic_check.py       (a few seconds)
 1. all connected graphs with 2..8 vertices: the inequality, equality only for stars (n >= 3);
 2. n = 9..12: all connected graphs with R < sqrt(n-1)+3/5, generated recursively (Lemmas 2-4 of the note): graphs with a leaf come from
    such graphs with n-1 vertices, leafless ones from such graphs with n vertices by adding edges;
 3. the eight formulas for attaching a leaf to T1..T4.
Floating point (double) is used; the closest that any candidate comes to the threshold 3/5 is printed."""
import math
import warnings

import networkx as nx
import numpy as np
from networkx.generators.atlas import graph_atlas_g

warnings.filterwarnings("ignore")
LIMIT, TOL = 0.6, 1e-9
nearest = [9.0]


def R(G):
    d = dict(G.degree())
    return math.fsum(1 / math.sqrt(d[u] * d[v]) for u, v in G.edges())


def eps(G):
    return R(G) - math.sqrt(len(G) - 1)


def gap(G):
    return R(G) ** 2 - (len(G) - 1) - np.linalg.eigvalsh(nx.to_numpy_array(G))[-2]


def is_star(G):
    return G.number_of_edges() == len(G) - 1 == max(d for _, d in G.degree())


def small(G):
    e = eps(G)
    nearest[0] = min(nearest[0], abs(e - LIMIT))
    return e < LIMIT + TOL


class Bag:
    """collects graphs up to isomorphism"""

    def __init__(self):
        self.buckets, self.items = {}, []

    def add(self, G):
        key = (tuple(sorted(d for _, d in G.degree())), nx.weisfeiler_lehman_graph_hash(G, iterations=3))
        if any(nx.is_isomorphic(G, H) for H in self.buckets.get(key, [])):
            return
        self.buckets.setdefault(key, []).append(G)
        self.items.append(G)


def types(n):
    """T1 star, T2 star plus an edge, T3 star with one edge subdivided, T4 star plus a path on three leaves (n vertices each)"""
    T1 = nx.star_graph(n - 1)
    T2 = T1.copy(); T2.add_edge(1, 2)
    T3 = nx.star_graph(n - 2); T3.add_edge(1, n - 1)
    T4 = T2.copy(); T4.add_edge(2, 3)
    return [T1, T2, T3, T4]


def part1():
    worst = min((gap(G), len(G)) for G in graph_atlas_g() if len(G) >= 3 and nx.is_connected(G) and not is_star(G))
    assert all(abs(gap(G)) < 1e-9 for G in graph_atlas_g() if len(G) >= 3 and nx.is_connected(G) and is_star(G))
    # n = 8: a connected graph on 8 vertices is a connected graph on 7 vertices plus one vertex
    base = np.array([nx.to_numpy_array(G) for G in graph_atlas_g() if len(G) == 7 and nx.is_connected(G)])
    fam = Bag()
    total = 0
    for mask in range(1, 128):
        M = np.zeros((len(base), 8, 8))
        M[:, :7, :7] = base
        M[:, 7, :7] = M[:, :7, 7] = [(mask >> i) & 1 for i in range(7)]
        d = M.sum(2)
        r = 0.5 * np.einsum("ni,nij,nj->n", d ** -0.5, M, d ** -0.5)
        g = r ** 2 - 7 - np.linalg.eigvalsh(M)[:, -2]
        star = (d.max(1) == 7) & (d.sum(1) == 14)
        assert np.all(np.abs(g[star]) < 1e-9)
        worst = min(worst, (g[~star].min(), 8))
        total += len(M)
        for i in np.nonzero(r - math.sqrt(7) < LIMIT + TOL)[0]:
            fam.add(nx.from_numpy_array(M[i]))
    print(f"n <= 8: inequality holds; smallest R^2-(n-1)-lambda_2 of a non-star: {worst[0]:.6f} (n={worst[1]}); 8-vertex graphs tested (with repetitions): {total}")
    print(f"n = 8: {len(fam.items)} graphs with R < sqrt(n-1)+3/5")
    return fam.items


def part2(fam):
    for n in range(9, 13):
        bag = Bag()
        for G in fam:
            G = nx.convert_node_labels_to_integers(G)
            for u in range(n - 1):
                H = G.copy(); H.add_edge(u, n - 1)
                if small(H):
                    bag.add(H)
        i = 0
        while i < len(bag.items):
            G = bag.items[i]; i += 1
            for e in list(nx.non_edges(G)):
                H = G.copy(); H.add_edge(*e)
                if small(H):
                    bag.add(H)
        fam = bag.items
        print(f"n = {n}: {len(fam)} graphs with R < sqrt(n-1)+3/5; smallest R^2-(n-1)-lambda_2 of a non-star: {min(gap(G) for G in fam if not is_star(G)):.6f}")
        assert all(gap(G) > 1 for G in fam if not is_star(G))
    assert len(fam) == 4 and all(any(nx.is_isomorphic(G, T) for G in fam) for T in types(12))
    print("n = 12: exactly T1, T2, T3, T4")
    print(f"closest distance of a candidate to the threshold 3/5: {nearest[0]:.6f}")


def part3(nmax=300):
    s2, s3, s6 = math.sqrt(2), math.sqrt(3), math.sqrt(6)
    low = 9.0
    for n in range(13, nmax):
        r, p, q = math.sqrt(n - 1), math.sqrt(n - 2), math.sqrt(n - 3)
        _, T2, T3, T4 = types(n - 1)
        rows = [(T2, 5, p + .5 + 1 / s2 - (3 - 3 / s2) / p), (T2, 1, p + 1 / s6 + 1 / s3 - (2 - 1 / s2 - 1 / s3) / p),
                (T3, 2, q + s2 - (2 - s2) / q), (T3, 1, q + 2 / s3 - (1 - 1 / s3) / q), (T3, n - 2, q + .5 + 1 / s2 - (1 - 1 / s2) / q),
                (T4, 5, p + 2 / s6 + 1 / s2 - (4 - 3 / s2 - 1 / s3) / p), (T4, 2, p + .5 + 1 / s2 - (2.5 - s2) / p),
                (T4, 1, p + 1 / 3 + 1 / s6 + 1 / s3 - (3 - 1 / s2 - 2 / s3) / p)]
        for T, v, value in rows:
            G = T.copy(); G.add_edge(v, "new")
            assert abs(R(G) - value) < 1e-9
            low = min(low, value - r)
    assert low > LIMIT
    print(f"table of attachments: formulas correct for 13 <= n < {nmax}; smallest R - sqrt(n-1): {low:.4f}")


if __name__ == "__main__":
    part2(part1())
    part3()
