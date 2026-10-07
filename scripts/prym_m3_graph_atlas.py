#!/usr/bin/env python3
"""Enumerate connected stable weighted genus-three multigraphs, including loops.

This is an exhaustive computation inside V <= 4, E <= 6, not a Lean proof
of graph classification or of any Prym multiplication theorem. Those bounds
are proved from explicit incidence/genus/stability data in BoundaryLedger.lean.
"""

from __future__ import annotations

import argparse
import itertools
import json
from collections import Counter
from pathlib import Path


def compositions(total: int, length: int):
    if length == 1:
        yield (total,)
        return
    for head in range(total + 1):
        for tail in compositions(total - head, length - 1):
            yield (head,) + tail


def positions(vertices: int):
    return tuple((i, j) for i in range(vertices) for j in range(i, vertices))


def valences(vertices: int, multiplicities: tuple[int, ...]):
    degrees = [0] * vertices
    for (i, j), count in zip(positions(vertices), multiplicities, strict=True):
        degrees[i] += count
        degrees[j] += count
    return tuple(degrees)


def connected(vertices: int, multiplicities: tuple[int, ...]) -> bool:
    neighbors = [set() for _ in range(vertices)]
    for (i, j), count in zip(positions(vertices), multiplicities, strict=True):
        if count and i != j:
            neighbors[i].add(j)
            neighbors[j].add(i)
    seen, pending = {0}, [0]
    while pending:
        for nxt in neighbors[pending.pop()] - seen:
            seen.add(nxt)
            pending.append(nxt)
    return len(seen) == vertices


def canonical(genera: tuple[int, ...], multiplicities: tuple[int, ...]):
    """Lexicographic minimum over all vertex permutations, including genera."""
    vertices = len(genera)
    entries = dict(zip(positions(vertices), multiplicities, strict=True))
    candidates = []
    for permutation in itertools.permutations(range(vertices)):
        permuted_genera = tuple(genera[i] for i in permutation)
        permuted_edges = tuple(
            entries[tuple(sorted((permutation[i], permutation[j])))]
            for i, j in positions(vertices)
        )
        candidates.append((permuted_genera, permuted_edges))
    return min(candidates)


def enumerate_graphs():
    graphs = set()
    for vertices in range(1, 5):
        for edges in range(vertices - 1, 7):
            genus_sum = 3 - (edges - vertices + 1)
            if genus_sum < 0:
                continue
            for multiplicities in compositions(edges, len(positions(vertices))):
                if not connected(vertices, multiplicities):
                    continue
                degrees = valences(vertices, multiplicities)
                for genera in compositions(genus_sum, vertices):
                    if all(2 * genus - 2 + degree > 0
                           for genus, degree in zip(genera, degrees, strict=True)):
                        graphs.add(canonical(genera, multiplicities))
    return sorted(graphs, key=lambda item: (sum(item[1]), len(item[0]), item))


def compact_type_name(genera, degrees, cycle_rank):
    if cycle_rank:
        return None
    if len(genera) == 1:
        return "smooth genus three"
    if sorted(genera) == [1, 2]:
        return "elliptic and genus two"
    if sorted(genera) == [1, 1, 1]:
        return "chain of three elliptics"
    if sorted(zip(genera, degrees)) == [(0, 3), (1, 1), (1, 1), (1, 1)]:
        return "rational center and three elliptic leaves"
    raise AssertionError("Unexpected compact-type graph")


def graph_record(index, genera, multiplicities):
    vertices, edges = len(genera), sum(multiplicities)
    degrees = valences(vertices, multiplicities)
    cycle_rank = edges - vertices + 1
    return {
        "id": f"G3-{index:03d}",
        "vertices": [
            {"id": i, "genus": genus, "valence": degree,
             "stability_weight": 2 * genus - 2 + degree,
             "pointed_component_dimension": 3 * genus - 3 + degree,
             "normalization_bicanonical_dimension": 3 * genus - 3 + 2 * degree}
            for i, (genus, degree) in enumerate(zip(genera, degrees, strict=True))
        ],
        "edges": [
            {"source": i, "target": j, "multiplicity": count}
            for (i, j), count in zip(positions(vertices), multiplicities, strict=True)
            if count
        ],
        "vertex_count": vertices,
        "node_count": edges,
        "cycle_rank": cycle_rank,
        "component_genus_sum": sum(genera),
        "stratum_dimension": 6 - edges,
        "normalization_bicanonical_dimension_sum": 6 + edges,
        "locally_free_two_torsion_exponent": 6 - cycle_rank,
        "locally_free_nontrivial_two_torsion_count": 2 ** (6 - cycle_rank) - 1,
        "compact_type": cycle_rank == 0,
        "compact_type_name": compact_type_name(genera, degrees, cycle_rank),
    }


def verify(records):
    """Check each emitted graph from its edge list, independently of generators."""
    keys = set()
    for record in records:
        vertices = len(record["vertices"])
        genera = tuple(v["genus"] for v in record["vertices"])
        entries = {(i, j): 0 for i, j in positions(vertices)}
        neighbors = [set() for _ in range(vertices)]
        degrees = [0] * vertices
        edges = 0
        for edge in record["edges"]:
            i, j, count = edge["source"], edge["target"], edge["multiplicity"]
            assert 0 <= i <= j < vertices and count > 0
            assert entries[i, j] == 0
            entries[i, j] = count
            degrees[i] += count
            degrees[j] += count
            edges += count
            neighbors[i].add(j)
            neighbors[j].add(i)
        reached = {0}
        while True:
            enlarged = reached | set().union(*(neighbors[v] for v in reached))
            if enlarged == reached:
                break
            reached = enlarged
        assert len(reached) == vertices
        assert sum(genera) + edges - vertices + 1 == 3
        assert all(2 * g - 2 + d > 0 for g, d in zip(genera, degrees, strict=True))
        assert sum(degrees) == 2 * edges
        assert vertices <= 4 and edges <= 6
        assert record["vertex_count"] == vertices and record["node_count"] == edges
        assert [v["valence"] for v in record["vertices"]] == degrees
        assert sum(v["pointed_component_dimension"] for v in record["vertices"]) == 6 - edges
        assert sum(v["normalization_bicanonical_dimension"] for v in record["vertices"]) - edges == 6
        b = edges - vertices + 1
        assert 0 <= b <= 3 and record["cycle_rank"] == b
        assert 2 * sum(genera) + b == 6 - b
        key = canonical(genera, tuple(entries[position] for position in positions(vertices)))
        assert key not in keys
        keys.add(key)
    counts = {
        "total": len(records),
        "by_node_count": [sum(r["node_count"] == n for r in records) for n in range(7)],
        "by_vertex_count": [sum(r["vertex_count"] == n for r in records) for n in range(1, 5)],
        "by_cycle_rank": [sum(r["cycle_rank"] == n for r in records) for n in range(4)],
    }
    assert counts == {
        "total": 42,
        "by_node_count": [1, 2, 5, 9, 12, 8, 5],
        "by_vertex_count": [4, 12, 15, 11],
        "by_cycle_rank": [4, 9, 14, 15],
    }
    return counts


def build_atlas():
    records = [graph_record(i, *graph) for i, graph in enumerate(enumerate_graphs(), start=1)]
    return {
        "scope": "Connected stable genus-three weighted multigraphs, up to vertex permutation",
        "certification": "Computational enumeration; graph classification not formalized in Lean",
        "lean_proved_search_bounds": {
            "vertex_count": 4, "node_count": 6,
            "module": "RequestProject.Parshin.PrymM3.BoundaryLedger",
        },
        "geometric_interpretation": {
            "dimension": "Uses Riemann-Roch, Serre duality, and component deformation theory externally",
            "two_torsion": "Locally free Pic^0 two-torsion over an algebraically closed field of characteristic zero; not the full compactified 63-label fiber",
            "warning": "A weighted graph does not distinguish hyperelliptic subloci, marked-point conditions, admissible-cover types, or smoothing frames",
        },
        "counts": verify(records),
        "graphs": records,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path(__file__).resolve().parents[1] / "docs/Parshin/prym-m3-graph-atlas.json")
    parser.add_argument("--check", action="store_true", help="Verify saved output equals fresh enumeration")
    args = parser.parse_args()
    atlas = build_atlas()
    if args.check:
        assert json.loads(args.output.read_text()) == atlas, "Saved atlas differs from fresh enumeration"
    else:
        args.output.write_text(json.dumps(atlas, indent=2) + "\n")
    print(json.dumps(atlas["counts"], sort_keys=True))


if __name__ == "__main__":
    main()
