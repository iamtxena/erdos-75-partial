/-
Erdős Problem #75, partial result on the triple Specker graph: definitions and statements.
No Mathlib. The proofs are in `Solution.lean`.

Vertices are increasing triples x₀ < x₁ < x₂ of a strictly ordered type. Two triples are
adjacent when, in one of the two orders, x₀ < x₁ < y₀ < x₂ < y₁ < y₂.
-/
namespace Erdos75

/-- `lt` is a strict linear order. -/
structure StrictLinear {α : Type u} (lt : α → α → Prop) : Prop where
  irrefl : ∀ a, ¬ lt a a
  trans : ∀ a b c, lt a b → lt b c → lt a c
  tri : ∀ a b, lt a b ∨ a = b ∨ lt b a

/-- An increasing triple, that is, a vertex of the Specker graph. -/
def Inc {α : Type u} (lt : α → α → Prop) (x : α × α × α) : Prop :=
  lt x.1 x.2.1 ∧ lt x.2.1 x.2.2

/-- The order pattern 112122. The graph joins `x` and `y` if `ArcOn lt x y` or `ArcOn lt y x`. -/
def ArcOn {α : Type u} (lt : α → α → Prop) (x y : α × α × α) : Prop :=
  lt x.1 x.2.1 ∧ lt x.2.1 y.1 ∧ lt y.1 x.2.2 ∧ lt x.2.2 y.2.1 ∧ lt y.2.1 y.2.2

/-- No two listed triples are adjacent. All ordered pairs are tested, hence both directions. -/
def Indep {α : Type u} (lt : α → α → Prop) (S : List (α × α × α)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬ ArcOn lt x y

/-! ### The dyadic grid `H_L` -/

abbrev Triple := Nat × Nat × Nat
/-- A start `a` and a scale `i`. -/
abbrev Index := Nat × Nat

abbrev Arc : Triple → Triple → Prop := ArcOn (fun a b : Nat => a < b)

/-- T(a,i) = (a, a+2^i, a+2^(i+1)). -/
def triple (p : Index) : Triple := (p.1, p.1 + 2^p.2, p.1 + 2^(p.2+1))

def Valid (L : Nat) (p : Index) : Prop := p.1 < 2^L ∧ p.2 < L

def Independent (S : List Index) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ¬ Arc (triple p) (triple q)

/-- `H_L` has exactly L·2^L vertices. -/
def GridSize : Prop := ∀ L : Nat,
  ∃ V : List Index, V.Nodup ∧ V.length = L * 2^L ∧ (∀ p, p ∈ V ↔ Valid L p) ∧
    ∀ p q, triple p = triple q → p = q

/-- α(H_L) ≤ 6·2^L. -/
def GridUpper : Prop := ∀ (L : Nat) (S : List Index),
  S.Nodup → (∀ p ∈ S, Valid L p) → Independent S → S.length ≤ 6 * 2^L

/-- α(H_L) = a. -/
def GridMax (L a : Nat) : Prop :=
  (∃ S : List Index, S.Nodup ∧ (∀ p ∈ S, Valid L p) ∧ Independent S ∧ S.length = a) ∧
  ∀ S : List Index, S.Nodup → (∀ p ∈ S, Valid L p) → Independent S → S.length ≤ a

/-! ### The two sides of the boxed theorem

For n ≥ 2 the condition 2^(k-1) < n ≤ 2^k says exactly k = ⌈log₂ n⌉. -/

/-- f_S(n) ≤ 36n/⌈log₂ n⌉ over every strict linear order containing an increasing sequence. -/
def UpperBound.{u} : Prop := ∀ (α : Type u) (lt : α → α → Prop), StrictLinear lt →
  ∀ g : Nat → α, (∀ a b, a < b → lt (g a) (g b)) →
  ∀ n k : Nat, 2 ≤ n → 2^(k-1) < n ∧ n ≤ 2^k →
    ∃ V : List (α × α × α), V.Nodup ∧ V.length = n ∧ (∀ x ∈ V, Inc lt x) ∧
      ∀ S, S.Nodup → S ⊆ V → Indep lt S → S.length * k ≤ 36 * n

/-- n/(2⌈log₂ 3n⌉-2) ≤ f_S(n) over every strict linear order. -/
def LowerBound.{u} : Prop := ∀ (α : Type u) (lt : α → α → Prop), StrictLinear lt →
  ∀ (V : List (α × α × α)) (K : Nat), V.Nodup → (∀ x ∈ V, Inc lt x) → 3 * V.length ≤ 2^K →
    ∃ S, S.Nodup ∧ S ⊆ V ∧ Indep lt S ∧ V.length ≤ S.length * (2*K - 2)

/-- If every sequence is strictly bounded (as in ω₁), then no colouring by natural
numbers is proper. The existence of such an order is not proved here. -/
def UncountableChromatic.{u} : Prop := ∀ (α : Type u) (lt : α → α → Prop), Nonempty α →
  StrictLinear lt → (∀ f : Nat → α, ∃ b, ∀ n, lt (f n) b) →
  ¬ ∃ c : α × α × α → Nat, ∀ x y, Inc lt x → Inc lt y → ArcOn lt x y → c x ≠ c y

end Erdos75
