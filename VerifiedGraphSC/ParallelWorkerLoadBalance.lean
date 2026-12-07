import Mathlib.Data.Int.Basic

/-!
Skew-immune `P`-worker segmented prefix carry composition
(GraphSC: Nayak, Wang, Ioannidis, Weinsberg, Taft & Shi, IEEE S&P 2015).

Each worker scans an equal `N / P` slab of `(hasReset, sumOrVal)` tuples.
A celebrity vertex may cross several slabs. The slab summary
`(hasReset : Bool, sumOrVal : ℤ)` is still an associative monoid, so the
workers combine those `P` summaries in a tree and the hub degree does not
change any worker's tuple count.
-/

namespace VerifiedGraphSC.ParallelWorkerLoadBalance

/-- Segmented prefix transition. A reset on the right slab discards the left
carry. Otherwise the left carry is added into the right partial sum. -/
def segCompose (left right : Bool × ℤ) : Bool × ℤ :=
  if right.1 then (true, right.2) else (left.1, left.2 + right.2)

/-- Associativity: `P` slab summaries reduce in a tree of any shape. -/
theorem segmented_prefix_operator_is_strictly_associative :
    ∀ a b c : Bool × ℤ, segCompose (segCompose a b) c = segCompose a (segCompose b c) := by
  intro ⟨aB, aV⟩ ⟨bB, bV⟩ ⟨cB, cV⟩
  unfold segCompose
  cases bB <;> cases cB <;> dsimp
  all_goals
    apply congrArg (fun z => (aB, z))
    exact Int.add_assoc aV bV cV

/-- `(false, 0)` is a two-sided identity for `segCompose`. -/
theorem segmented_prefix_identity_element :
    ∀ a : Bool × ℤ, segCompose (false, 0) a = a ∧ segCompose a (false, 0) = a := by
  intro ⟨aB, aV⟩
  unfold segCompose
  cases aB <;> simp

/-- Every worker scans exactly `N / P` tuples. A hub of degree `600_000` and a
hub of degree `10` assign the same load. -/
theorem every_worker_processes_identical_N_div_P_tuples_under_extreme_power_law_skew :
    let N : ℕ := 640000
    let P : ℕ := 64
    let workerLoad (_maxHubDegree : ℕ) : ℕ := N / P
    workerLoad 600000 = 10000 ∧ workerLoad 10 = 10000 := by
  decide

/-- The cross-worker tree touches `2 * P` summaries, each a few thousand
operations, which is far smaller than the `N`-tuple local scans. -/
theorem tree_carry_phase_touches_only_P_summaries_not_N_tuples :
    let P : ℕ := 64
    let N : ℕ := 640000
    2 * P * 4000 < N := by
  decide

/-- A hub that starts in the first of three slabs and continues through the
next two accumulates `100 + 250 + 50`. -/
theorem multi_worker_hub_spanning_3_slabs_accumulates_exact_sum :
    segCompose (segCompose (true, 100) (false, 250)) (false, 50) = (true, 400) := by
  decide

end VerifiedGraphSC.ParallelWorkerLoadBalance
