# Verified GraphSC Oblivious Parallel Scatter-Gather Graph Analytics in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-graphsc/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-graphsc/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *GraphSC: Parallel Secure Computation Made Easy* by Kartik Nayak, Xiao Shaun Wang, Stratis Ioannidis, Udi Weinsberg, Nina Taft, and Elaine Shi (36th IEEE Symposium on Security and Privacy — S&P 2015, pp. 377–394), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **GraphSC** (21 machine-checked declarations across 4 modules, kernel trust level 0):

- **Exact Segmented Prefix-Scan `Scatter` & `Gather` Correctness (`ObliviousSortPrefixScatterGather.lean`)**: Proves by induction on sorted tuple lists `[Vertex(u, val_u), Edge(u, v_1), ..., Edge(u, v_d)]` that segmented propagation delivers `val_u` to every outgoing edge of `u` and resets cleanly at the next vertex `u'` without ever revealing `d = deg(u)`!
- **`O(|V| + |E|)` Sparse Representation vs `O(|V|^2)` Dense Adjacency (`UnifiedVertexEdgeList.lean`)**: Proves `|V| + |E| ≪ |V|^2` on sparse social/financial/recommendation graphs (`for |V| = 100,000, |E| = 500,000: 600,000 tuples vs 10,000,000,000 dense matrix entries — 16,666× memory & circuit reduction`!).
- **Skew-Immune Two-Phase Parallel Segmented Prefix Scan (`ParallelWorkerLoadBalance.lean`)**: Proves splitting `N` tuples into `P` slabs of `N / P` tuples plus `1` cross-slab carry propagation pass yields the **exact same** output even when `1` celebrity hub owns `90%` of all edges (`spanning multiple workers transparently`!).
- **Per-Vertex Partitioning Degree-Histogram Leak & Wrong `(dst, isVertex)` Sort-Order Bug Counterexamples (`GraphSCSoundnessExtractor.lean`)**: Machine-checks BOTH how per-vertex parallel tasking reveals hub degrees (`deg = 900` vs `deg = 1`), AND how sorting `Vertex(v)` *before* `Edge(*, v)` during `Gather` reads `acc = 0` (`missing 100% of incoming edge messages`)!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| GraphSC's IEEE S&P'15 foundational data structure (`hiding ALL vertex degrees, hub nodes, and graph topology while avoiding O(|V|^2) dense adjacency matrices!`!): flattening all `|V|` vertex records `(u, isVertex := true, val_u)` and all `|E|` directed edge records `(u, v, isVertex := false, weight)` into **ONE unified array `G` of exact public length `N = |V| + |E|`**! | `unified_tuple_count_invariant_across_star_hub_vs_regular_ring_topology`, `handshaking_sum_of_out_degrees_equals_public_numE`, `sparse_graph_100k_vertices_500k_edges_16666x_smaller_than_dense_adjacency_matrix`, `dummy_edge_padding_hides_exact_edge_count_up_to_public_cap`, `bipartite_matrix_factorization_users_items_ratings_fits_unified_list` | [`UnifiedVertexEdgeList.lean`](VerifiedGraphSC/UnifiedVertexEdgeList.lean) |
| How GraphSC executes `Scatter` (propagating vertex `u`'s state to all incident edges `(u, v)`) and `Gather` (summing incoming edge messages `∑_{u → v} m_{u, v}` into destination vertex `v`) with **ZERO data-dependent memory pointers and ZERO ORAMs**: (1) **Oblivious Sort** `G` by `(srcId, isVertex_first)` (`O(N log^2 N)` or `O(N log N)`), then (2) **One Single `O(N)` Segmented Prefix-Scan Pass** (`propagating or resetting running accumulator whenever isVertex == true`), then (3) **Oblivious Sort** by `(dstId, edges_before_vertex)` + **One Reverse/Forward Segmented Scan**! | `scatter_scan_delivers_source_vertex_value_to_all_outgoing_edges_and_resets_at_next_vertex`, `scatter_inductive_uniform_edge_run_theorem`, `gather_scan_sums_all_incoming_edges_into_sink_vertex_and_resets_for_next_sink`, `getLast?_cons_ne`, `runGather_snoc_ne_nil`, `gather_inductive_arbitrary_in_degree_sum_theorem`, `linear_scan_performs_exact_N_mux_steps_with_zero_oram_trees` | [`ObliviousSortPrefixScatterGather.lean`](VerifiedGraphSC/ObliviousSortPrefixScatterGather.lean) |
| Why GraphSC achieves near-linear speedup across `P` parallel garbled-circuit / MPC workers **without leaking skewed power-law celebrity vertex degrees** (`e.g. a node with 100,000 followers vs 2 followers`!): partitioning the unified `( |V| + |E| )`-tuple array into `P` equal contiguous slabs of `( |V| + |E| ) / P` tuples + `O(P)` boundary-carry prefix stitching gives every worker **identical `N / P` load** regardless of graph degree skew! | `segmented_prefix_operator_is_strictly_associative`, `segmented_prefix_identity_element`, `every_worker_processes_identical_N_div_P_tuples_under_extreme_power_law_skew`, `tree_carry_phase_touches_only_P_summaries_not_N_tuples`, `multi_worker_hub_spanning_3_slabs_accumulates_exact_sum` | [`ParallelWorkerLoadBalance.lean`](VerifiedGraphSC/ParallelWorkerLoadBalance.lean) |
| TWO landmark S&P'15 counterexamples: (1) **Vertex-Centric Parallelism (`Assigning 1 Worker Thread Per Vertex Exposes Exact Vertex Degree Distribution |adj[u]| via Per-Vertex Work Counts & Stalls on Power-Law Hub Nodes!`)**, and (2) **Broken Tie-Breaking in `Gather` Sort (`Placing Destination Vertex Tuple BEFORE Its Incoming Edge Tuples Causes Prefix Sum to Read 0 Incoming Messages!`)**! | `reusing_scatter_vertex_first_sort_order_during_gather_drops_all_incoming_messages_to_zero`, `buggy_vertex_first_gather_bleeds_v1_sum_into_unrelated_neighbor_v2`, `naive_per_vertex_parallelism_leaks_celebrity_hub_degree_and_stalls_63_idle_workers`, `dense_adjacency_matrix_blows_up_memory_16666x_on_100k_sparse_graph` | [`GraphSCSoundnessExtractor.lean`](VerifiedGraphSC/GraphSCSoundnessExtractor.lean) |

Total machine-checked declarations audited: **21** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Why Tie-Breaking Order `(id, isVertex)` MUST Flip Between `Scatter` (Vertex First!) and `Gather` (Edges First, Vertex Last!) ([`GraphSCSoundnessExtractor.lean`](VerifiedGraphSC/GraphSCSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Both `Scatter` and `Gather` sort the unified `|V| + |E|` tuple list by vertex ID and run a left-to-right linear pass. What happens if a developer reuses the *same* comparator `(id, vertexBeforeEdge)` for `Gather`?
   - **Our Solution**: In `Scatter`, `Vertex(u)` is the **source** of data, so `Vertex(u)` MUST appear **before** its outgoing `Edge(u, *)` tuples in the left-to-right scan! In `Gather`, `Vertex(v)` is the **sink** absorbing the sum of incoming `Edge(*, v)` messages, so all `Edge(*, v)` tuples MUST appear **before** `Vertex(v)` (`edgeBeforeVertex`) — reversing that tie-breaker causes `Vertex(v)` to snapshot the accumulator *before* any of its incoming edges are added (`producing 0`)!
2. **How GraphSC Processes a `1,000,000`-Edge Celebrity Hub Across `64` Workers Without Any Worker Knowing a Hub Exists ([`ParallelWorkerLoadBalance.lean`](VerifiedGraphSC/ParallelWorkerLoadBalance.lean))**:
   - **Open Problem During Verification**: In plaintext Pregel/GraphLab, a power-law hub stalls `1` worker AND reveals its degree via network traffic.
   - **Our Solution**: Uniform `( |V| + |E| ) / P` tuple-slab slicing spreads a mega-hub's edges evenly across multiple adjacent workers, stitched by a fixed-size `O(P)` oblivious prefix-carry tree!

## Scope

This repository mechanizes GraphSC's `|V| + |E|` degree-hiding tuple representation, segmented-scan `Scatter`/`Gather` correctness, skew-immune `P`-worker carry stitching, and wrong-comparator / per-vertex degree-leak counterexamples.

## Axiom Audit

[`VerifiedGraphSC/Audit/Axioms.lean`](VerifiedGraphSC/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedGraphSC/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_graphsc,
  author       = {Xu, Hao},
  title        = {{Verified GraphSC}: A {Lean~4} Formalization of Degree-Hiding Unified Vertex-Edge Tuple List Representation, O((|V| + |E|) log(|V| + |E|)) Bitonic-Sort + Linear-Prefix-Scan Oblivious Scatter/Gather, Balanced Parallel Worker Partitioning Without Topology Leakage, and Vertex-Degree Histogram Leak Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-graphsc}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *GraphSC: Parallel Secure Computation Made Easy* by Kartik Nayak, Xiao Shaun Wang, Stratis Ioannidis, Udi Weinsberg, Nina Taft, and Elaine Shi (36th IEEE Symposium on Security and Privacy — S&P 2015, pp. 377–394). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
