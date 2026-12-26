/- Non-vacuity checks for the hypotheses and definitions in `Challenge.lean`. -/
import Solution
namespace Erdos75

/-- The natural numbers satisfy the hypotheses of both bounds. -/
theorem nat_linear : StrictLinear (fun a b : Nat => a < b) :=
  ⟨Nat.lt_irrefl, fun _ _ _ => Nat.lt_trans, Nat.lt_trichotomy⟩

example : ∀ n k : Nat, 2 ≤ n → 2^(k-1) < n ∧ n ≤ 2^k →
    ∃ V : List Triple, V.Nodup ∧ V.length = n ∧ (∀ x ∈ V, Inc (· < ·) x) ∧
      ∀ S, S.Nodup → S ⊆ V → Indep (· < ·) S → S.length * k ≤ 36 * n :=
  upper_bound Nat (· < ·) nat_linear id (fun _ _ h => h)

-- An actual edge of the grid, and an independent set using both charging rules.
example : Valid 3 (0,1) ∧ Valid 3 (3,1) ∧ Arc (triple (0,1)) (triple (3,1)) := by
  simp [Valid, Arc, ArcOn, triple]
example : ∃ S : List Index, S.Nodup ∧ (∀ p ∈ S, Valid 3 p) ∧ Independent S ∧
    HasLarger S (0,0) ∧ ¬ HasLarger S (0,2) := by
  refine ⟨[(0,0),(0,2)], ?_⟩
  simp [List.nodup_cons, Valid, Independent, HasLarger, Arc, ArcOn, triple]
example : ¬ Valid 3 (8,0) ∧ ¬ Valid 3 (0,3) := by simp [Valid]
-- The exponent condition at and just above a power of two.
example : 2^(3-1) < 8 ∧ 8 ≤ 2^3 ∧ 2^(4-1) < 9 ∧ 9 ≤ 2^4 := by decide
-- The checkers reject a wrong size, an edge inside a set, and an incomplete cover.
example : witOk 3 17 wit3 = false ∧ witOk 3 2 [(0,1),(3,1)] = false ∧
    coverOk 3 15 cover3 = false ∧ coverOk 3 16 cover3.tail = false := by decide +kernel

end Erdos75
