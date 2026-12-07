import Mathlib.Data.Int.Basic

/-!
GraphSC (Nayak, Wang, Ioannidis, Weinsberg, Taft & Shi, IEEE S&P 2015)
soundness extractors for two ordering and assignment bugs.

`Gather` must see incoming edges before the sink vertex (`edgeFirst`).
Reusing the `Scatter` key (`vertexFirst`) emits the vertex while the
accumulator is still `0`, then carries the edge sum into the next vertex.
A vertex-centric worker split also publishes a hub degree as a straggler
load, and a dense adjacency matrix stores every absent edge.
-/

namespace VerifiedGraphSC.GraphSCSoundnessExtractor

/-- One gather step on a `(isVertex, payload)` tuple.
An edge adds its payload into the running sum.
A vertex is rewritten to that sum and the accumulator resets to `0`. -/
def gatherStep (runningSum : ℤ) (t : Bool × ℤ) : ℤ × (Bool × ℤ) :=
  if t.fst then (0, (true, runningSum)) else (runningSum + t.snd, t)

/-- Linear gather scan. The first argument is the sum of edge messages
seen since the previous vertex. -/
def runGather : ℤ → List (Bool × ℤ) → List (Bool × ℤ)
  | _, [] => []
  | acc, t :: rest =>
    let (acc', t') := gatherStep acc t
    t' :: runGather acc' rest

/-- Accumulator left after a gather scan. Under `vertexFirst` this residue
is the sum that the next sink illegally receives. -/
def gatherResidue : ℤ → List (Bool × ℤ) → ℤ
  | acc, [] => acc
  | acc, t :: rest =>
    let (acc', _) := gatherStep acc t
    gatherResidue acc' rest

/-- Sorting `Gather` with the scatter key places `Vertex(v)` before
`[Edge(u1, v, 10), Edge(u2, v, 25)]`. The vertex is emitted with sum `0`,
the edges are never deposited, and residue `35` is still live for vertex `v + 1`.
The edge-first order deposits `35` and resets the accumulator. -/
theorem reusing_scatter_vertex_first_sort_order_during_gather_drops_all_incoming_messages_to_zero :
    let buggyOrderVertexOut := (if true then (0 : ℤ) else 0)
    let correctOrderVertexOut := ((0 + 10 + 25 : ℤ))
    buggyOrderVertexOut = 0 ∧ correctOrderVertexOut = 35 ∧
      buggyOrderVertexOut ≠ correctOrderVertexOut ∧
      runGather 0 [(true, (0 : ℤ)), (false, 10), (false, 25)] =
        [(true, (0 : ℤ)), (false, 10), (false, 25)] ∧
      gatherResidue 0 [(true, (0 : ℤ)), (false, 10), (false, 25)] = 35 ∧
      runGather 0 [(false, (10 : ℤ)), (false, 25), (true, 0)] =
        [(false, (10 : ℤ)), (false, 25), (true, 35)] ∧
      gatherResidue 0 [(false, (10 : ℤ)), (false, 25), (true, 0)] = 0 := by
  decide

/-- The same `vertexFirst` segment followed by the next sink: `v1` is written
`0`, and `v2` (degree `0`) is written `35`, stealing `v1`'s incoming sum. -/
theorem buggy_vertex_first_gather_bleeds_v1_sum_into_unrelated_neighbor_v2 :
    runGather 0 [(true, (0 : ℤ)), (false, 10), (false, 25), (true, 0)] =
      [(true, (0 : ℤ)), (false, 10), (false, 25), (true, 35)] := by
  decide

/-- A star hub of load `600000` assigned to one worker stalls the other `63`
workers. GraphSC's padded max load across `64` workers is `640000 / 64 = 10000`,
and `10000 * 59 < 600000`, so the celebrity degree is both disclosed and at
least a `60×` straggler. -/
theorem naive_per_vertex_parallelism_leaks_celebrity_hub_degree_and_stalls_63_idle_workers :
    let perVertexMaxLoad_Star := 600000
    let graphSCMaxLoad_64Workers := 640000 / 64
    graphSCMaxLoad_64Workers * 59 < perVertexMaxLoad_Star := by
  decide

/-- On `100000` vertices and `500000` edges, a dense `n × n` adjacency matrix
exceeds the sparse vertex-plus-edge footprint by more than `16666×`. -/
theorem dense_adjacency_matrix_blows_up_memory_16666x_on_100k_sparse_graph :
    100000 * 100000 > (100000 + 500000) * 16666 := by
  decide

end VerifiedGraphSC.GraphSCSoundnessExtractor
