/-
Erdős Problem #75, partial result on the triple Specker graph: proofs of the statements
in `Challenge.lean`. Zero Mathlib, zero sorry, zero native_decide, no added axioms.
-/
import Challenge

namespace Erdos75

/-! ### The grid and the charging argument -/

theorem triple_inj (p q : Index) (h : triple p = triple q) : p = q := by
  simp only [triple, Prod.mk.injEq] at h
  have he : 2^p.2 = 2^q.2 := by omega
  have := Nat.pow_lt_pow_iff_right (a := 2) (n := p.2) (m := q.2) (by decide)
  have := Nat.pow_lt_pow_iff_right (a := 2) (n := q.2) (m := p.2) (by decide)
  exact Prod.ext h.1 (by omega)

def grid (L : Nat) (starts : List Nat) : List Index :=
  starts.flatMap fun a => (List.range L).map (fun i => (a,i))

theorem mem_grid {L : Nat} {s : List Nat} {p : Index} :
    p ∈ grid L s ↔ p.1 ∈ s ∧ p.2 < L := by
  cases p
  simp [grid]

theorem grid_spec (L : Nat) (s : List Nat) (hs : s.Nodup) :
    (grid L s).Nodup ∧ (grid L s).length = s.length * L := by
  induction s with
  | nil => simp [grid]
  | cons a t ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hs
    obtain ⟨hn, hl⟩ := ih ht
    change (((List.range L).map (fun i => (a,i))) ++ grid L t).Nodup ∧
      (((List.range L).map (fun i => (a,i))) ++ grid L t).length = (a::t).length * L
    refine ⟨List.nodup_append.mpr ⟨?_,hn,?_⟩, ?_⟩
    · exact List.pairwise_map.mpr (List.nodup_range.imp fun h e => h (congrArg Prod.snd e))
    · intro p hp q hq e
      subst q
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
      exact ha (mem_grid.mp hq).1
    · simp [hl, Nat.add_mul, Nat.add_comm]

theorem dyadic_vertices (L : Nat) :
    ∃ V : List Index, V.Nodup ∧ V.length = L * 2^L ∧ (∀ p, p ∈ V ↔ Valid L p) ∧
      ∀ p q, triple p = triple q → p = q := by
  obtain ⟨hn, hl⟩ := grid_spec L _ (List.nodup_range (n := 2^L))
  exact ⟨grid L (List.range (2^L)), hn, by simpa [Nat.mul_comm] using hl,
    fun p => by simp [mem_grid, Valid], triple_inj⟩

/-- A witness at least two scales higher at the same start. -/
def HasLarger (S : List Index) (p : Index) : Prop :=
  ∃ M, (p.1,M) ∈ S ∧ p.2 + 2 ≤ M

def lastPt (p : Index) := p.1 + 2^(p.2+1)

theorem collision {S : List Index} {p q : Index} (hi : Independent S)
    (hq : q ∈ S) (hp : HasLarger S p) (he : lastPt p = lastPt q)
    (hg : p.2 + 2 ≤ q.2) : False := by
  obtain ⟨M, hM, hM'⟩ := hp
  have h₁ : 2^(p.2+1) < 2^q.2 := Nat.pow_lt_pow_of_lt (by decide) hg
  have h₂ : 2^(p.2+1) < 2^M := Nat.pow_lt_pow_of_lt (by decide) hM'
  have h₃ : 2^M < 2^(M+1) := Nat.pow_lt_pow_of_lt (by decide) (by omega)
  have := Nat.two_pow_pos q.2
  apply hi q hq _ hM
  unfold lastPt at he
  rw [Nat.two_pow_succ q.2] at he
  simp only [Arc, ArcOn, triple, Nat.two_pow_succ q.2]
  have := Nat.two_pow_pos p.2
  omega

open Classical in
noncomputable def slot (L : Nat) (S : List Index) (p : Index) : Nat :=
  if HasLarger S p then 2 * 2^L + 2 * lastPt p + p.2 % 2
  else 2 * p.1 + p.2 % 2

theorem slot_lt {L : Nat} (S : List Index) (p : Index) (hp : Valid L p) :
    slot L S p < 6 * 2^L := by
  have h : 2^(p.2+1) ≤ 2^L := Nat.pow_le_pow_right (by decide) hp.2
  have := hp.1
  unfold slot lastPt
  split <;> omega

theorem slot_inj {L : Nat} {S : List Index} (hv : ∀ p ∈ S, Valid L p)
    (hi : Independent S) {p q : Index} (hp : p ∈ S) (hq : q ∈ S)
    (he : slot L S p = slot L S q) : p = q := by
  have ap := (hv p hp).1
  have aq := (hv q hq).1
  unfold slot at he
  split at he <;> split at he
  · rename_i h₁ h₂
    have e : lastPt p = lastPt q := by omega
    have a : ¬ p.2 + 2 ≤ q.2 := collision hi hq h₁ e
    have b : ¬ q.2 + 2 ≤ p.2 := collision hi hp h₂ e.symm
    have eq : p.2 = q.2 := by omega
    unfold lastPt at e
    rw [eq] at e
    exact Prod.ext (by omega) eq
  · omega
  · omega
  · rename_i h₁ h₂
    have e : p.1 = q.1 := by omega
    have a : ¬ p.2 + 2 ≤ q.2 := fun h => h₁ ⟨q.2, by rw [e]; exact hq, h⟩
    have b : ¬ q.2 + 2 ≤ p.2 := fun h => h₂ ⟨p.2, by rw [← e]; exact hp, h⟩
    exact Prod.ext e (by omega)

theorem dyadic_upper (L : Nat) (S : List Index) (hn : S.Nodup)
    (hv : ∀ p ∈ S, Valid L p) (hi : Independent S) : S.length ≤ 6 * 2^L := by
  have h : (S.map (slot L S)).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp_of_mem
      (fun hp hq hne he => hne (slot_inj hv hi hp hq he)) hn)
  have sub : S.map (slot L S) ⊆ List.range (6 * 2^L) := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (slot_lt S p (hv _ hp))
  simpa using h.length_le_of_subset sub

/- A split is the highest bit where the two endpoints differ.
   The colour records that level and which half holds the middle point. -/
def InBox (K : Nat) (x : Triple) : Prop :=
  x.1 < x.2.1 ∧ x.2.1 < x.2.2 ∧ x.2.2 < 2^K

def Split (x : Triple) (i : Nat) : Prop :=
  x.1 / 2^i < x.2.2 / 2^i ∧ x.1 / 2^(i+1) = x.2.2 / 2^(i+1)

theorem split_exists (x : Triple) (K : Nat) (hx : InBox K x) :
    ∃ i, 1 ≤ i ∧ i < K ∧ Split x i := by
  obtain ⟨ha,hb,hc⟩ := hx
  have he : x.1 / 2^K = x.2.2 / 2^K :=
    (Nat.div_eq_of_lt (by omega)).trans (Nat.div_eq_of_lt hc).symm
  clear hc
  induction K with
  | zero => simp at he; omega
  | succ k ih =>
    by_cases h : x.1 / 2^k = x.2.2 / 2^k
    · obtain ⟨i,hi,hk,hs⟩ := ih h
      exact ⟨i,hi,by omega,hs⟩
    · have hle : x.1 / 2^k ≤ x.2.2 / 2^k := Nat.div_le_div_right (by omega)
      have hk : 1 ≤ k := by
        cases k with
        | zero => simp at he; omega
        | succ k => omega
      exact ⟨k,hk,by omega,by unfold Split; exact ⟨by omega,he⟩⟩

def label (x : Triple) (i : Nat) : Nat :=
  2 * (i - 1) + if x.1 / 2^i = x.2.1 / 2^i then 0 else 1

theorem different {x y : Triple} {i j : Nat} (h : Arc x y)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (sx : Split x i) (sy : Split y j) :
    label x i ≠ label y j := by
  intro eq
  unfold label at eq
  have e : i = j := by split at eq <;> split at eq <;> omega
  subst j
  obtain ⟨a,b,c,d,_⟩ := h
  have h₁ : x.1 / 2^i ≤ x.2.1 / 2^i := Nat.div_le_div_right (Nat.le_of_lt a)
  have h₂ : x.2.1 / 2^i ≤ y.1 / 2^i := Nat.div_le_div_right (Nat.le_of_lt b)
  have h₃ : y.1 / 2^i ≤ x.2.2 / 2^i := Nat.div_le_div_right (Nat.le_of_lt c)
  have h₄ : x.2.2 / 2^i ≤ y.2.1 / 2^i := Nat.div_le_div_right (Nat.le_of_lt d)
  obtain ⟨lx,px⟩ := sx
  obtain ⟨ly,py⟩ := sy
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at px py
  split at eq <;> split at eq <;> omega

theorem specker_colouring (K : Nat) :
    ∃ c : Triple → Nat, (∀ x, InBox K x → c x < 2 * (K-1)) ∧
      ∀ x y, InBox K x → InBox K y → Arc x y → c x ≠ c y := by
  classical
  let level (x : Triple) := if h : InBox K x then (split_exists x K h).choose else 0
  have spec (x : Triple) (hx : InBox K x) :
      1 ≤ level x ∧ level x < K ∧ Split x (level x) := by
    simp only [level, dite_eq_left hx]
    exact (split_exists x K hx).choose_spec
  refine ⟨fun x => label x (level x), ?_, ?_⟩
  · intro x hx
    obtain ⟨hi,hk,_⟩ := spec x hx
    simp only [label]
    split <;> omega
  · intro x y hx hy h
    obtain ⟨hi,_,sx⟩ := spec x hx
    obtain ⟨hj,_,sy⟩ := spec y hy
    exact different h hi hj sx sy

/-- For every size n ≥ 2 choose a grid spanning it and the preceding size. -/
theorem bracket (n : Nat) (hn : 2 ≤ n) :
    ∃ j, 1 ≤ j ∧ j * 2^j ≤ n ∧ n ≤ (j+1) * 2^(j+1) := by
  suffices ∀ b : Nat, n ≤ (b+1) * 2^(b+1) →
      ∃ j, 1 ≤ j ∧ j * 2^j ≤ n ∧ n ≤ (j+1) * 2^(j+1) from
    this n (Nat.le_trans (by omega : n ≤ n+1)
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))
  intro b
  induction b with
  | zero =>
    intro h
    exact ⟨1,by decide,hn,by simp at h; omega⟩
  | succ b ih =>
    intro h
    by_cases h' : n ≤ (b+1) * 2^(b+1)
    · exact ih h'
    · exact ⟨b+1,by omega,by omega,h⟩

/-- k is the ceiling of log₂ n. All bounds use integer arithmetic. -/
theorem specker_upper (n k : Nat) (hn : 2 ≤ n)
    (hk : 2^(k-1) < n ∧ n ≤ 2^k) :
    ∃ V : List Index, V.Nodup ∧ V.length = n ∧
      ∀ S : List Index, S.Nodup → S ⊆ V → Independent S → S.length * k ≤ 36 * n := by
  obtain ⟨j,hj,hlo,hhi⟩ := bracket n hn
  obtain ⟨V,hnd,hlen,hmem,_⟩ := dyadic_vertices (j+1)
  have hpow : 2^(k-1) < 2^(j+(j+1)) := by
    rw [Nat.pow_add]
    exact Nat.lt_of_lt_of_le hk.1 (Nat.le_trans hhi
      (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := j))))
  have hlog := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
  refine ⟨V.take n, hnd.sublist (List.take_sublist n V),
    List.length_take_of_le (by omega), ?_⟩
  intro S hs hs' hi
  have hsub := List.Subset.trans hs' (List.take_subset n V)
  have hupper := dyadic_upper (j+1) S hs (fun p hp => (hmem p).mp (hsub hp)) hi
  calc
    S.length * k ≤ (6 * 2^(j+1)) * (3*j) := Nat.mul_le_mul hupper (by omega)
    _ = 36 * (j * 2^j) := by rw [Nat.pow_succ, show 36 = 6 * 2 * 3 by decide]; ac_rfl
    _ ≤ 36 * n := Nat.mul_le_mul_left _ hlo


/-! ### Exact maxima of small grids

An upper bound is certified by a list of parts covering all vertices. A part is a vertex,
an edge or a 5-cycle, and meets an independent set in at most 1, 1 or 2 vertices. -/

def adjB (p q : Index) : Bool :=
  let x := triple p; let y := triple q
  (decide (x.2.1 < y.1) && decide (y.1 < x.2.2) && decide (x.2.2 < y.2.1)) ||
  (decide (y.2.1 < x.1) && decide (x.1 < y.2.2) && decide (y.2.2 < x.2.1))

theorem triple_inc (p : Index) : Inc (fun a b : Nat => a < b) (triple p) := by
  have := Nat.two_pow_pos p.2
  simp only [Inc, triple, Nat.two_pow_succ p.2]
  omega

theorem adjB_iff (p q : Index) :
    adjB p q = true ↔ Arc (triple p) (triple q) ∨ Arc (triple q) (triple p) := by
  have hp := triple_inc p
  have hq := triple_inc q
  simp only [Inc] at hp hq
  simp only [adjB, Arc, ArcOn, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

def partOk : List Index → Bool
  | [_] => true
  | [a,b] => adjB a b
  | [a,b,c,d,e] => adjB a b && adjB b c && adjB c d && adjB d e && adjB e a
  | _ => false

def cap (P : List Index) : Nat := if P.length = 5 then 2 else 1

def coverOk (L a : Nat) (C : List (List Index)) : Bool :=
  C.all partOk && decide ((C.map cap).sum ≤ a) &&
  (List.range (2^L)).all fun s => (List.range L).all fun i => C.flatten.contains (s,i)

def witOk (L a : Nat) (S : List Index) : Bool :=
  decide S.Nodup && S.all (fun p => decide (p.1 < 2^L) && decide (p.2 < L)) &&
  S.all (fun p => S.all fun q => !adjB p q) && decide (S.length = a)

theorem wit_sound {L a : Nat} {S : List Index} (h : witOk L a S = true) :
    ∃ S : List Index, S.Nodup ∧ (∀ p ∈ S, Valid L p) ∧ Independent S ∧ S.length = a := by
  simp only [witOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  refine ⟨S, h1, h2, fun p hp q hq e => ?_, h4⟩
  have := h3 p hp q hq
  rw [(adjB_iff p q).mpr (.inl e)] at this
  exact Bool.noConfusion this

theorem part_bound {S : List Index} (hi : Independent S) {P : List Index}
    (h : partOk P = true) : (P.filter (fun p => S.contains p)).length ≤ cap P := by
  have key : ∀ p q, adjB p q = true → ¬ (S.contains p = true ∧ S.contains q = true) := by
    intro p q e ⟨hp,hq⟩
    simp only [List.contains_iff_mem] at hp hq
    rcases (adjB_iff p q).mp e with e | e
    · exact hi p hp q hq e
    · exact hi q hq p hp e
  unfold partOk at h
  split at h
  · exact Nat.le_trans (List.length_filter_le _ _) (by simp [cap])
  · rename_i a b
    have := key a b h
    cases ha : S.contains a <;> cases hb : S.contains b <;> simp_all [cap]
  · rename_i a b c d e
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := h
    have k1 := key _ _ h1
    have k2 := key _ _ h2
    have k3 := key _ _ h3
    have k4 := key _ _ h4
    have k5 := key _ _ h5
    clear key h1 h2 h3 h4 h5
    simp only [List.filter_cons, List.filter_nil, cap]
    generalize S.contains a = a' at *
    generalize S.contains b = b' at *
    generalize S.contains c = c' at *
    generalize S.contains d = d' at *
    generalize S.contains e = e' at *
    revert k1 k2 k3 k4 k5
    cases a' <;> cases b' <;> cases c' <;> cases d' <;> cases e' <;> simp
  · exact Bool.noConfusion h

theorem cover_sound {L a : Nat} {C : List (List Index)} (h : coverOk L a C = true)
    (S : List Index) (hn : S.Nodup) (hv : ∀ p ∈ S, Valid L p) (hi : Independent S) :
    S.length ≤ a := by
  simp only [coverOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, List.contains_iff_mem] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  have sub : S ⊆ C.flatten.filter (fun p => S.contains p) := by
    intro p hp
    exact List.mem_filter.mpr ⟨h3 p.1 (hv p hp).1 p.2 (hv p hp).2, by simpa using hp⟩
  refine Nat.le_trans (hn.length_le_of_subset sub) (Nat.le_trans ?_ h2)
  clear h2 h3 sub
  induction C with
  | nil => simp
  | cons P C ih =>
    have := part_bound hi (h1 P (by simp))
    have := ih fun Q hQ => h1 Q (by simp [hQ])
    simp only [List.flatten_cons, List.filter_append, List.length_append, List.map_cons,
      List.sum_cons]
    omega

def wit1 : List Index :=
  [(0,0),(1,0)]
def wit2 : List Index :=
  [(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,0)]
def wit3 : List Index :=
  [(0,0),(0,2),(1,0),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(5,0),(6,0),
  (7,0)]
def wit4 : List Index :=
  [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(4,0),(5,0),(6,0),(6,1),(7,0),(8,0),
  (9,0),(10,0),(10,3),(11,0),(11,2),(11,3),(12,0),(12,2),(12,3),(13,0),(13,1),(13,2),(13,3),(14,0),
  (14,1),(14,2),(14,3),(15,0),(15,1),(15,2),(15,3)]
def wit5 : List Index :=
  [(0,0),(0,2),(0,3),(1,0),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),
  (4,2),(4,3),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(12,1),(12,2),(13,0),(13,1),
  (14,0),(14,1),(15,0),(16,0),(17,0),(18,0),(19,0),(20,0),(20,4),(21,0),(21,4),(22,0),(22,4),
  (23,0),(23,3),(23,4),(24,0),(24,3),(24,4),(25,0),(25,3),(25,4),(26,0),(26,3),(26,4),(27,0),
  (27,2),(27,3),(27,4),(28,0),(28,2),(28,3),(28,4),(29,0),(29,1),(29,2),(29,3),(29,4),(30,0),
  (30,1),(30,2),(30,3),(30,4),(31,0),(31,1),(31,2),(31,3),(31,4)]
def cover1 : List (List Index) :=
  [[(0,0)],[(1,0)]]
def cover2 : List (List Index) :=
  [[(3,1),(0,1)],[(0,0)],[(1,0)],[(1,1)],[(2,0)],[(2,1)],[(3,0)]]
def cover3 : List (List Index) :=
  [[(6,2),(1,2)],[(3,2),(0,1)],[(0,2),(5,2)],[(4,2),(1,1)],[(2,1),(5,1)],[(6,1),(3,1)],[(7,1),
  (4,1)],[(7,2),(2,2)],[(0,0)],[(1,0)],[(2,0)],[(3,0)],[(4,0)],[(5,0)],[(6,0)],[(7,0)]]
def cover4 : List (List Index) :=
  [[(0,0)],[(1,0)],[(2,0)],[(3,0)],[(4,0)],[(5,0)],[(6,0)],[(7,0)],[(8,0)],[(9,0)],[(10,0)],
  [(11,0)],[(12,0)],[(13,0)],[(13,2)],[(14,0)],[(15,0)],[(1,2),(7,3)],[(2,2),(8,3)],[(5,2),(12,2)],
  [(8,1),(11,2)],[(11,1),(14,1)],[(12,1),(15,1)],[(0,1),(3,1),(6,3),(15,3),(3,3)],[(3,2),(9,2),
  (14,2),(1,3),(10,3)],[(0,2),(6,2),(13,1),(10,1),(7,1)],[(5,3),(2,1),(5,1),(8,2),(14,3)],[(7,2),
  (4,1),(1,1),(4,3),(13,3)],[(0,3),(9,3),(6,1),(9,1),(12,3)],[(11,3),(2,3),(15,2),(10,2),(4,2)]]

theorem grid_max_1 : GridMax 1 2 :=
  ⟨wit_sound (S := wit1) (by decide +kernel), cover_sound (C := cover1) (by decide +kernel)⟩
theorem grid_max_2 : GridMax 2 7 :=
  ⟨wit_sound (S := wit2) (by decide +kernel), cover_sound (C := cover2) (by decide +kernel)⟩
theorem grid_max_3 : GridMax 3 16 :=
  ⟨wit_sound (S := wit3) (by decide +kernel), cover_sound (C := cover3) (by decide +kernel)⟩
theorem grid_max_4 : GridMax 4 37 :=
  ⟨wit_sound (S := wit4) (by decide +kernel), cover_sound (C := cover4) (by decide +kernel)⟩
/-- Only attainability of 78 is checked in Lean. Optimality for L = 5 is not. -/
theorem grid_attained_5 : ∃ S : List Index,
    S.Nodup ∧ (∀ p ∈ S, Valid 5 p) ∧ Independent S ∧ S.length = 78 :=
  wit_sound (S := wit5) (by decide +kernel)

/-! ### Transfer to an arbitrary strict linear order -/

section Order
variable {α : Type u} {lt : α → α → Prop}

theorem reflect (hl : StrictLinear lt) {g : Nat → α} (hg : ∀ a b, a < b → lt (g a) (g b))
    {a b : Nat} : lt (g a) (g b) ↔ a < b := by
  refine ⟨fun h => ?_, hg a b⟩
  rcases Nat.lt_trichotomy a b with h' | h' | h'
  · exact h'
  · subst h'; exact absurd h (hl.irrefl _)
  · exact absurd (hl.trans _ _ _ h (hg _ _ h')) (hl.irrefl _)

def lift (g : Nat → α) (p : Index) : α × α × α :=
  (g (triple p).1, g (triple p).2.1, g (triple p).2.2)

theorem lift_arc (hl : StrictLinear lt) {g : Nat → α} (hg : ∀ a b, a < b → lt (g a) (g b))
    (p q : Index) : ArcOn lt (lift g p) (lift g q) ↔ Arc (triple p) (triple q) := by
  simp only [ArcOn, lift, reflect hl hg]

theorem lift_inj (hl : StrictLinear lt) {g : Nat → α} (hg : ∀ a b, a < b → lt (g a) (g b))
    {p q : Index} (h : lift g p = lift g q) : p = q := by
  have gi : ∀ a b, g a = g b → a = b := by
    intro a b e
    rcases Nat.lt_trichotomy a b with h' | h' | h'
    · have := hg _ _ h'; rw [e] at this; exact absurd this (hl.irrefl _)
    · exact h'
    · have := hg _ _ h'; rw [e] at this; exact absurd this (hl.irrefl _)
  simp only [lift, Prod.mk.injEq] at h
  exact triple_inj p q (Prod.ext (gi _ _ h.1) (Prod.ext (gi _ _ h.2.1) (gi _ _ h.2.2)))

theorem countP_lt {p q : α → Bool} {l : List α} (h : ∀ x, p x = true → q x = true)
    {a : α} (ha : a ∈ l) (hp : p a = false) (hq : q a = true) : l.countP p < l.countP q := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    have mono : l.countP p ≤ l.countP q := List.countP_mono_left fun x _ => h x
    simp only [List.countP_cons]
    rcases List.mem_cons.mp ha with e | e
    · subst e; simp only [hp, hq]; simp; omega
    · have := ih e
      have hb := h b
      cases hp' : p b <;> cases hq' : q b <;> simp_all <;> omega

end Order

theorem classes {β : Type u} (c : β → Nat) (t : Nat) : ∀ (m : Nat) (V : List β),
    (∀ x ∈ V, c x < m) → (∀ i, i < m → (V.filter (fun x => c x == i)).length ≤ t) →
    V.length ≤ m * t := by
  intro m
  induction m with
  | zero =>
    intro V h _
    cases V with
    | nil => simp
    | cons a l => exact absurd (h a (by simp)) (by omega)
  | succ m ih =>
    intro V h hc
    have split : V.length = (V.filter (fun x => c x == m)).length +
        (V.filter (fun x => !(c x == m))).length := by
      clear h hc
      induction V with
      | nil => rfl
      | cons a l ih => cases h : (c a == m) <;> simp [h] <;> omega
    have h1 := hc m (by omega)
    have h2 := ih (V.filter (fun x => !(c x == m))) (by
      intro x hx
      obtain ⟨hx, hne⟩ := List.mem_filter.mp hx
      have := h x hx
      simp at hne
      omega) (by
      intro i hi
      refine Nat.le_trans ?_ (hc i (by omega))
      rw [List.filter_filter]
      have hs : ∀ l : List β, (l.filter (fun x => (c x == i) && !(c x == m))).length ≤
          (l.filter (fun x => c x == i)).length := by
        intro l
        rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
        exact List.countP_mono_left fun x _ hx => by
          simp only [Bool.and_eq_true] at hx; exact hx.1
      exact hs V)
    rw [Nat.succ_mul]
    omega

theorem pigeon {β : Type u} (c : β → Nat) (m : Nat) (V : List β) (h : ∀ x ∈ V, c x < m) :
    ∃ i, V.length ≤ (V.filter (fun x => c x == i)).length * m := by
  apply Classical.byContradiction
  intro hn
  have hn : ∀ i, (V.filter (fun x => c x == i)).length * m < V.length := fun i =>
    Nat.lt_of_not_le fun hi => hn ⟨i, hi⟩
  have h0 := hn 0
  have hm : 0 < m := by
    cases V with
    | nil => simp at h0
    | cons a l => exact Nat.lt_of_le_of_lt (Nat.zero_le _) (h a (by simp))
  have := classes c ((V.length - 1) / m) m V h fun i _ => by
    rw [Nat.le_div_iff_mul_le hm]
    have := hn i
    omega
  have := Nat.mul_div_le (V.length - 1) m
  omega

/-! ### The main statements -/

theorem grid_size : GridSize := dyadic_vertices
theorem grid_upper : GridUpper := dyadic_upper

theorem upper_bound : UpperBound := by
  intro α lt hl g hg n k hn hk
  obtain ⟨V, hnd, hlen, hV⟩ := specker_upper n k hn hk
  refine ⟨V.map (lift g), ?_, by simpa using hlen, ?_, ?_⟩
  · exact List.pairwise_map.mpr (hnd.imp fun h e => h (lift_inj hl hg e))
  · intro x hx
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    have := triple_inc p
    exact ⟨hg _ _ this.1, hg _ _ this.2⟩
  · intro S hS hsub hi
    -- pull S back to the indices of V whose image lies in S
    classical
    let S' := V.filter (fun p => decide (lift g p ∈ S))
    have h1 : S'.length * k ≤ 36 * n := by
      refine hV S' (hnd.sublist List.filter_sublist) (fun p hp => (List.mem_filter.mp hp).1) ?_
      intro p hp q hq e
      have hp := of_decide_eq_true (List.mem_filter.mp hp).2
      have hq := of_decide_eq_true (List.mem_filter.mp hq).2
      exact hi _ hp _ hq ((lift_arc hl hg p q).mpr e)
    have h2 : S.length ≤ (S'.map (lift g)).length := by
      refine hS.length_le_of_subset fun x hx => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hsub hx)
      exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, decide_eq_true hx⟩, rfl⟩
    rw [List.length_map] at h2
    exact Nat.le_trans (Nat.mul_le_mul_right k h2) h1

theorem lower_bound : LowerBound := by
  intro α lt hl V K hnd hinc hK
  classical
  let G : List α := V.flatMap fun x => [x.1, x.2.1, x.2.2]
  have hG : G.length = 3 * V.length := by
    show (V.flatMap fun x => [x.1, x.2.1, x.2.2]).length = 3 * V.length
    clear hnd hinc hK G
    induction V with
    | nil => rfl
    | cons a l ih => simp [ih]; omega
  have m0 : ∀ x ∈ V, x.1 ∈ G ∧ x.2.1 ∈ G ∧ x.2.2 ∈ G := by
    intro x hx
    refine ⟨?_,?_,?_⟩ <;> exact List.mem_flatMap.mpr ⟨x, hx, by simp⟩
  -- the rank of a ground point
  let rk : α → Nat := fun z => G.countP (fun w => decide (lt w z))
  have mono : ∀ a b, a ∈ G → lt a b → rk a < rk b := by
    intro a b ha h
    exact countP_lt (fun x hx => decide_eq_true (hl.trans _ _ _ (of_decide_eq_true hx) h)) ha
      (decide_eq_false (hl.irrefl a)) (decide_eq_true h)
  have top : ∀ a ∈ G, rk a < 2^K := by
    intro a ha
    have : rk a < G.countP (fun _ => true) :=
      countP_lt (fun _ _ => rfl) ha (decide_eq_false (hl.irrefl a)) rfl
    have := List.countP_le_length (p := fun _ : α => true) (l := G)
    omega
  let R : α × α × α → Triple := fun x => (rk x.1, rk x.2.1, rk x.2.2)
  have box : ∀ x ∈ V, InBox K (R x) := by
    intro x hx
    obtain ⟨h0,h1,h2⟩ := m0 x hx
    exact ⟨mono _ _ h0 (hinc x hx).1, mono _ _ h1 (hinc x hx).2, top _ h2⟩
  obtain ⟨c, hc, hp⟩ := specker_colouring K
  obtain ⟨i, hi⟩ := pigeon (fun x => c (R x)) (2*(K-1)) V fun x hx => hc _ (box x hx)
  refine ⟨V.filter (fun x => c (R x) == i), hnd.sublist List.filter_sublist,
    fun x hx => (List.mem_filter.mp hx).1, ?_, by
      rwa [show 2*K-2 = 2*(K-1) by omega]⟩
  intro x hx y hy h
  obtain ⟨hx, ex⟩ := List.mem_filter.mp hx
  obtain ⟨hy, ey⟩ := List.mem_filter.mp hy
  obtain ⟨x0,x1,x2⟩ := m0 x hx
  obtain ⟨y0,y1,_⟩ := m0 y hy
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  refine hp _ _ (box x hx) (box y hy)
    ⟨mono _ _ x0 h1, mono _ _ x1 h2, mono _ _ y0 h3, mono _ _ x2 h4, mono _ _ y1 h5⟩ ?_
  exact (eq_of_beq ex).trans (eq_of_beq ey).symm

/-- Some colour occurs above every bound, if each point carries some colour. -/
theorem frequent {α : Type u} {lt : α → α → Prop} (hl : StrictLinear lt)
    (hb : ∀ f : Nat → α, ∃ b, ∀ n, lt (f n) b) (P : Nat → α → Prop) (w : α)
    (h : ∀ a, lt w a → ∃ n, P n a) : ∃ n, ∀ z, ∃ a, lt z a ∧ P n a := by
  apply Classical.byContradiction
  intro hn
  have : ∀ n, ∃ z, ∀ a, lt z a → ¬ P n a := by
    intro n
    apply Classical.byContradiction
    intro h'
    apply hn
    refine ⟨n, fun z => Classical.byContradiction fun hz => h' ⟨z, fun a ha hP => hz ⟨a, ha, hP⟩⟩⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice this
  obtain ⟨b, hb'⟩ := hb f
  obtain ⟨d, hd⟩ := hb (fun n => if n = 0 then b else w)
  have h0 := hd 0
  have h1 := hd 1
  simp at h0 h1
  obtain ⟨n, hP⟩ := h d h1
  exact hf n d (hl.trans _ _ _ (hb' n) h0) hP

theorem uncountable_chromatic : UncountableChromatic := by
  intro α lt ⟨w⟩ hl hb ⟨c, hc⟩
  have g2 : ∀ a b, ∃ n, ∀ z, ∃ d, lt z d ∧ c (a,b,d) = n := fun a b =>
    frequent hl hb (fun n d => c (a,b,d) = n) w fun d _ => ⟨_, rfl⟩
  have g1 : ∀ a, ∃ n, ∀ z, ∃ b, lt z b ∧ ∀ z, ∃ d, lt z d ∧ c (a,b,d) = n := fun a =>
    frequent hl hb (fun n b => ∀ z, ∃ d, lt z d ∧ c (a,b,d) = n) w fun b _ => g2 a b
  obtain ⟨n, g0⟩ := frequent hl hb
    (fun n a => ∀ z, ∃ b, lt z b ∧ ∀ z, ∃ d, lt z d ∧ c (a,b,d) = n) w fun a _ => g1 a
  obtain ⟨x0, _, hx⟩ := g0 w
  obtain ⟨x1, h1, hx⟩ := hx x0
  obtain ⟨y0, h2, hy⟩ := g0 x1
  obtain ⟨x2, h3, ex⟩ := hx y0
  obtain ⟨y1, h4, hy⟩ := hy x2
  obtain ⟨y2, h5, ey⟩ := hy y1
  exact hc (x0,x1,x2) (y0,y1,y2) ⟨h1, hl.trans _ _ _ h2 h3⟩ ⟨hl.trans _ _ _ h3 h4, h5⟩
    ⟨h1,h2,h3,h4,h5⟩ (ex.trans ey.symm)

end Erdos75

#print axioms Erdos75.grid_size
#print axioms Erdos75.grid_upper
#print axioms Erdos75.grid_max_1
#print axioms Erdos75.grid_max_2
#print axioms Erdos75.grid_max_3
#print axioms Erdos75.grid_max_4
#print axioms Erdos75.grid_attained_5
#print axioms Erdos75.upper_bound
#print axioms Erdos75.lower_bound
#print axioms Erdos75.uncountable_chromatic
