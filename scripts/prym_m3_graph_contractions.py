#!/usr/bin/env python3
"""Independently check the genus-three graph atlas by edge contraction.

This script does not import the primary enumeration generator. It first finds
all connected, all-rational trivalent genus-three multigraphs (four vertices
and six edges), then closes that collection under contractions. Contracting a
loop increases its vertex genus; contracting another edge merges its vertices.

Completeness rests on the external fact that every stable weighted graph can
be refined to an all-rational trivalent graph. This remains a computational
classification and comparison, not a Lean proof of that refinement theorem or
of graph-classification completeness. No curve or Prym theorem is checked.
"""

from __future__ import annotations

import argparse
import itertools
import json
from pathlib import Path


GraphKey = tuple[tuple[int, ...], tuple[int, ...]]


def canonical_key(genera: list[int], matrix: list[list[int]]) -> GraphKey:
    """A weighted adjacency key, minimized over independently defined relabelings.

    Diagonal entries count loops once; an off-diagonal entry counts the edges
    between those two vertices. Only the upper triangle is stored in the key.
    """
    vertices = len(genera)
    return min(
        (
            tuple(genera[permutation[i]] for i in range(vertices)),
            tuple(
                matrix[permutation[i]][permutation[j]]
                for i in range(vertices)
                for j in range(i, vertices)
            ),
        )
        for permutation in itertools.permutations(range(vertices))
    )


def decode_key(key: GraphKey) -> tuple[list[int], list[list[int]]]:
    genera, upper_triangle = key
    vertices = len(genera)
    matrix = [[0] * vertices for _ in range(vertices)]
    index = 0
    for i in range(vertices):
        for j in range(i, vertices):
            matrix[i][j] = matrix[j][i] = upper_triangle[index]
            index += 1
    assert index == len(upper_triangle)
    return list(genera), matrix


def is_connected(matrix: list[list[int]]) -> bool:
    reached = {0}
    while True:
        enlarged = reached | {
            j
            for i in reached
            for j, count in enumerate(matrix[i])
            if count and i != j
        }
        if enlarged == reached:
            return len(reached) == len(matrix)
        reached = enlarged


def graph_degrees(matrix: list[list[int]]) -> list[int]:
    # The row sum counts a loop once; its extra contribution counts it twice.
    return [sum(row) + row[i] for i, row in enumerate(matrix)]


def check_graph(key: GraphKey) -> None:
    genera, matrix = decode_key(key)
    vertices, edges = len(genera), sum(key[1])
    degrees = graph_degrees(matrix)
    assert is_connected(matrix)
    assert all(genus >= 0 for genus in genera)
    assert sum(genera) + edges - vertices + 1 == 3
    assert all(2 * genus - 2 + degree > 0
               for genus, degree in zip(genera, degrees, strict=True))
    assert sum(degrees) == 2 * edges


def maximal_trivalent_graphs() -> set[GraphKey]:
    """Generate only maximal graphs, by prescribed valences, without compositions."""
    vertices = 4
    off_diagonal_pairs = tuple(itertools.combinations(range(vertices), 2))
    graphs = set()
    # A trivalent vertex can carry at most one loop.
    for loops in itertools.product(range(2), repeat=vertices):
        required_degrees = [3 - 2 * count for count in loops]
        for multiplicities in itertools.product(range(4), repeat=len(off_diagonal_pairs)):
            degrees = [0] * vertices
            for (i, j), count in zip(off_diagonal_pairs, multiplicities, strict=True):
                degrees[i] += count
                degrees[j] += count
            if degrees != required_degrees:
                continue
            matrix = [[0] * vertices for _ in range(vertices)]
            for i, count in enumerate(loops):
                matrix[i][i] = count
            for (i, j), count in zip(off_diagonal_pairs, multiplicities, strict=True):
                matrix[i][j] = matrix[j][i] = count
            if is_connected(matrix):
                key = canonical_key([0] * vertices, matrix)
                check_graph(key)
                graphs.add(key)
    return graphs


def contract_edge(key: GraphKey, i: int, j: int) -> GraphKey:
    """Contract exactly one edge, retaining parallel edges and their new loops."""
    genera, matrix = decode_key(key)
    vertices = len(genera)
    assert 0 <= i <= j < vertices and matrix[i][j] > 0
    if i == j:
        genera[i] += 1
        matrix[i][i] -= 1
        return canonical_key(genera, matrix)

    keep = [vertex for vertex in range(vertices) if vertex != j]
    old_to_new = {vertex: index for index, vertex in enumerate(keep)}
    old_to_new[j] = old_to_new[i]
    new_genera = [genera[vertex] for vertex in keep]
    new_genera[old_to_new[i]] += genera[j]
    new_matrix = [[0] * (vertices - 1) for _ in range(vertices - 1)]
    for source in range(vertices):
        for target in range(source, vertices):
            count = matrix[source][target] - int((source, target) == (i, j))
            new_source, new_target = sorted((old_to_new[source], old_to_new[target]))
            new_matrix[new_source][new_target] += count
    for source in range(vertices - 1):
        for target in range(source + 1, vertices - 1):
            new_matrix[target][source] = new_matrix[source][target]
    return canonical_key(new_genera, new_matrix)


def contraction_closure(maximal: set[GraphKey]) -> set[GraphKey]:
    graphs, pending = set(maximal), list(maximal)
    while pending:
        key = pending.pop()
        genera, matrix = decode_key(key)
        for i in range(len(genera)):
            for j in range(i, len(genera)):
                if not matrix[i][j]:
                    continue
                contracted = contract_edge(key, i, j)
                check_graph(contracted)
                if contracted not in graphs:
                    graphs.add(contracted)
                    pending.append(contracted)
    return graphs


def graph_counts(graphs: set[GraphKey]) -> dict[str, int | list[int]]:
    return {
        "total": len(graphs),
        "by_node_count": [sum(sum(key[1]) == count for key in graphs)
                          for count in range(7)],
        "by_vertex_count": [sum(len(key[0]) == count for key in graphs)
                            for count in range(1, 5)],
        "by_cycle_rank": [sum(sum(key[1]) - len(key[0]) + 1 == count for key in graphs)
                          for count in range(4)],
    }


def check_saved_atlas(path: Path, graphs: set[GraphKey], counts: dict) -> None:
    """Reconstruct graph keys and independently recompute saved arithmetic."""
    atlas = json.loads(path.read_text())
    saved = set()
    for record in atlas["graphs"]:
        components = record["vertices"]
        vertices = len(components)
        assert [component["id"] for component in components] == list(range(vertices))
        genera = [component["genus"] for component in components]
        matrix = [[0] * vertices for _ in range(vertices)]
        for edge in record["edges"]:
            source, target, count = edge["source"], edge["target"], edge["multiplicity"]
            assert 0 <= source <= target < vertices and count > 0
            assert matrix[source][target] == 0
            matrix[source][target] = matrix[target][source] = count
        key = canonical_key(genera, matrix)
        check_graph(key)
        assert key not in saved, "Saved atlas repeats an isomorphism class"
        saved.add(key)

        degrees = graph_degrees(matrix)
        edges = sum(key[1])
        cycle_rank = edges - vertices + 1
        genus_sum = sum(genera)
        expected = {
            "vertex_count": vertices,
            "node_count": edges,
            "cycle_rank": cycle_rank,
            "component_genus_sum": genus_sum,
            "stratum_dimension": 6 - edges,
            "normalization_bicanonical_dimension_sum": 6 + edges,
            "locally_free_two_torsion_exponent": 2 * genus_sum + cycle_rank,
            "locally_free_nontrivial_two_torsion_count": 2 ** (2 * genus_sum + cycle_rank) - 1,
            "compact_type": cycle_rank == 0,
        }
        for name, value in expected.items():
            assert record[name] == value, f"Incorrect {name} in {record['id']}"
        for i, component in enumerate(components):
            genus, degree = genera[i], degrees[i]
            expected_component = {
                "valence": degree,
                "stability_weight": 2 * genus - 2 + degree,
                "pointed_component_dimension": 3 * genus - 3 + degree,
                "normalization_bicanonical_dimension": 3 * genus - 3 + 2 * degree,
            }
            for name, value in expected_component.items():
                assert component[name] == value, f"Incorrect component {name} in {record['id']}"
    assert saved == graphs, (
        f"Saved atlas differs: {len(graphs - saved)} missing and {len(saved - graphs)} extra"
    )
    assert atlas["counts"] == counts, "Saved count table differs from contraction closure"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Compare the saved atlas and its arithmetic")
    parser.add_argument(
        "--atlas", type=Path,
        default=Path(__file__).resolve().parents[1] / "docs/Parshin/prym-m3-graph-atlas.json",
        help="Saved atlas to compare; no files are written",
    )
    args = parser.parse_args()
    maximal = maximal_trivalent_graphs()
    graphs = contraction_closure(maximal)
    counts = graph_counts(graphs)
    if args.check:
        check_saved_atlas(args.atlas, graphs, counts)
    result = {
        "certification": "Independent computational contraction check; not a Lean proof",
        "maximal_trivalent_count": len(maximal),
        "counts": counts,
    }
    if args.check:
        result["saved_atlas_match"] = True
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
