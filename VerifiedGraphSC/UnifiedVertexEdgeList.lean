import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic

/-!
Degree-hiding unified `|V| + |E|` vertex-edge tuple representation
(GraphSC: Nayak, Wang, Ioannidis, Weinsberg, Taft & Shi, IEEE S&P 2015).

A graph with public totals `numV = |V|` and `numE = |E|` is stored as one flat
list of `numV + numE` homogeneous tuples. The list length depends only on those
public totals, so a star and a regular graph of the same size occupy the same
memory, and padding to a public edge cap hides the exact edge count.
-/

namespace VerifiedGraphSC.UnifiedVertexEdgeList

/-- Length of the flat vertex-edge tuple list. The third argument is a degree
bound that does not appear in the length. -/
def tupleListLen (v e : ℕ) (_maxDeg : ℕ) : ℕ := v + e

/-- A star (one hub of degree `numE`) and a uniform graph whose common degree is
`numE / max 1 numV` use the same number of tuples. -/
theorem unified_tuple_count_invariant_across_star_hub_vs_regular_ring_topology
    (numV numE : ℕ) :
    tupleListLen numV numE numE =
      tupleListLen numV numE (numE / max 1 numV) :=
  rfl

/-- If the out-degrees on `Finset.range numV` sum to the public edge count,
the per-vertex layout `(1 + outDeg u)` sums to `|V| + |E|`. -/
theorem handshaking_sum_of_out_degrees_equals_public_numE
    (numV numE : ℕ) (outDeg : ℕ → ℕ)
    (h : ∑ u ∈ Finset.range numV, outDeg u = numE) :
    numV + ∑ u ∈ Finset.range numV, outDeg u = numV + numE := by
  omega

/-- `600_000` sparse tuples are `16_666×` smaller than a dense `|V|²` matrix
on `100_000` vertices and `500_000` edges. -/
theorem sparse_graph_100k_vertices_500k_edges_16666x_smaller_than_dense_adjacency_matrix :
    (100000 + 500000) * 16666 < 100000 * 100000 := by
  decide

/-- Dummy edges that pad `actualE` up to a public cap `maxE` restore the
constant length `numV + maxE`. -/
theorem dummy_edge_padding_hides_exact_edge_count_up_to_public_cap
    (numV actualE maxE : ℕ) (h : actualE ≤ maxE) :
    (numV + actualE) + (maxE - actualE) = numV + maxE := by
  omega

/-- Users, items, and ratings share one list. `115_000` tuples are `400×`
under the dense `10_000 × 5_000` rating matrix (`434×` once the slack is counted). -/
theorem bipartite_matrix_factorization_users_items_ratings_fits_unified_list :
    let mfTuples (users items ratings : ℕ) := users + items + ratings
    mfTuples 10000 5000 100000 = 115000 ∧ 115000 * 400 < 10000 * 5000 := by
  decide

end VerifiedGraphSC.UnifiedVertexEdgeList
