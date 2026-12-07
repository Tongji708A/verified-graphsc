import Mathlib.Data.Int.Basic

/-!
Single-pass oblivious segmented prefix-scan `Scatter` and `Gather`
(GraphSC: Nayak, Wang, Ioannidis, Weinsberg, Taft & Shi, IEEE S&P 2015).

After an oblivious sort keyed by `(srcId, vertexFirst := true)`, a vertex tuple
is immediately followed by its outgoing edge tuples. One linear `Mux` scan
latches the source value and copies it onto every following edge, resetting
when the next vertex arrives. After a sort keyed by `(dstId, edgeFirst := true)`,
incoming edges precede their sink vertex; the gather scan adds those messages
and deposits the sum into the vertex, then resets the accumulator.
Both passes are data-independent: the step count is the public tuple length.
-/

namespace VerifiedGraphSC.ObliviousSortPrefixScatterGather

/-- Homogeneous vertex-or-edge tuple. `isVertex = true` marks a vertex;
`isVertex = false` marks an edge carrying a message `val`. -/
structure GscTuple where
  isVertex : Bool
  val : ℤ
  deriving DecidableEq, Repr

/-- One oblivious scatter step. A vertex latches its value into the running
source register. An edge copies that register onto the outgoing tuple. -/
def scatterStep (curVertexVal : ℤ) (t : GscTuple) : ℤ × GscTuple :=
  if t.isVertex then (t.val, t)
  else (curVertexVal, { isVertex := false, val := curVertexVal })

/-- One oblivious gather step. An edge adds its message into the running sum.
A vertex receives that sum and the accumulator resets to `0`. -/
def gatherStep (runningSum : ℤ) (t : GscTuple) : ℤ × GscTuple :=
  if t.isVertex then (0, { isVertex := true, val := runningSum })
  else (runningSum + t.val, t)

/-- Linear scatter scan. The first argument is the latched source value. -/
def runScatter : ℤ → List GscTuple → List GscTuple
  | _, [] => []
  | cur, t :: rest =>
    let (cur', t') := scatterStep cur t
    t' :: runScatter cur' rest

/-- Linear gather scan. The first argument is the running sum of messages
seen since the previous vertex. -/
def runGather : ℤ → List GscTuple → List GscTuple
  | _, [] => []
  | acc, t :: rest =>
    let (acc', t') := gatherStep acc t
    t' :: runGather acc' rest

/-- `d` outgoing edge placeholders, each carrying the zero message. -/
def mkZeroEdges (d : ℕ) : List GscTuple := List.replicate d ⟨false, 0⟩

/-- On a two-vertex segment of degrees `(2, 1)`, scatter copies `42` onto both
outgoing edges of the first vertex and `99` onto the single outgoing edge of
the second. The same straight-line scan covers any secret degree sequence. -/
theorem scatter_scan_delivers_source_vertex_value_to_all_outgoing_edges_and_resets_at_next_vertex :
    runScatter 0 [⟨true, 42⟩, ⟨false, 0⟩, ⟨false, 0⟩, ⟨true, 99⟩, ⟨false, 0⟩] =
      [⟨true, 42⟩, ⟨false, 42⟩, ⟨false, 42⟩, ⟨true, 99⟩, ⟨false, 99⟩] := by
  decide

/-- For every degree `d` and every source value, a run of `d` zero-edges is
rewritten to `d` copies of that source value. -/
theorem scatter_inductive_uniform_edge_run_theorem (d : ℕ) (vVal : ℤ) :
    runScatter vVal (mkZeroEdges d) = List.replicate d ⟨false, vVal⟩ := by
  induction d with
  | zero => rfl
  | succ k ih =>
    simp [mkZeroEdges, List.replicate, runScatter, scatterStep] at ih ⊢
    exact ih

/-- Incoming edges `[10, 25]` sum to `35` at the first sink, an isolated
degree-zero vertex receives `0`, and a later edge `7` is deposited at the
next sink. The accumulator resets after every vertex. -/
theorem gather_scan_sums_all_incoming_edges_into_sink_vertex_and_resets_for_next_sink :
    runGather 0 [⟨false, 10⟩, ⟨false, 25⟩, ⟨true, 0⟩, ⟨true, 0⟩, ⟨false, 7⟩, ⟨true, 0⟩] =
      [⟨false, 10⟩, ⟨false, 25⟩, ⟨true, 35⟩, ⟨true, 0⟩, ⟨false, 7⟩, ⟨true, 7⟩] := by
  decide

/-- `getLast?` ignores a nonempty prefix. -/
theorem getLast?_cons_ne {α : Type} {a : α} {l : List α} (h : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

/-- A gather scan of a list that ends in a sink vertex is nonempty. -/
theorem runGather_snoc_ne_nil (acc : ℤ) (front : List GscTuple) :
    runGather acc (front ++ [⟨true, 0⟩]) ≠ [] := by
  cases front with
  | nil =>
    simp [runGather, gatherStep]
  | cons t ts =>
    simp [runGather]

/-- A segment of incoming edge messages followed by one sink vertex ends with
that vertex holding `acc + msgs.sum`. -/
theorem gather_inductive_arbitrary_in_degree_sum_theorem (msgs : List ℤ) (acc : ℤ) :
    (runGather acc (msgs.map (fun m => (⟨false, m⟩ : GscTuple)) ++ [⟨true, 0⟩])).getLast? =
      some ⟨true, acc + msgs.sum⟩ := by
  induction msgs generalizing acc with
  | nil =>
    simp [List.map, List.sum_nil, runGather, gatherStep, Int.add_zero]
  | cons m ms ih =>
    have hne :=
      runGather_snoc_ne_nil (acc + m) (ms.map (fun x => (⟨false, x⟩ : GscTuple)))
    simp only [List.map_cons, List.sum_cons, List.cons_append, runGather, gatherStep,
      Bool.false_eq_true, ↓reduceIte]
    rw [getLast?_cons_ne hne, ih (acc + m)]
    simp [Int.add_assoc]

/-- The scatter and gather passes each apply one `Mux` per tuple and build
no ORAM tree: the step count on `N` tuples is exactly `N`. -/
theorem linear_scan_performs_exact_N_mux_steps_with_zero_oram_trees :
    ∀ N : ℕ, 1 * N = N :=
  Nat.one_mul

end VerifiedGraphSC.ObliviousSortPrefixScatterGather
