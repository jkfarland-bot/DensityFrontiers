import Mathlib

/-!
# The triple chain (paper 2, three-set frontier; source lanesC/D2 NOTE sec. 2-3, STEP1, EXT_STEP2 (a))

Points are `Pt = ℝ³`; families of subsets of `[K]` are Boolean predicates on indicator lists of length
`K`; the product measure `μ_w` is defined by conditioning on the first coordinate.
Main results: Lemma 0 (`T_length`, `T_card`, `T_nodup`, `T_antichain`, `T_interior`, `tau_coord`),
attainment (`T_attained`), Lemma C (`lemmaC`), Lemma E (`lemmaE`), section reduction
(`section_reduction`, `CL3_of_TP3`), Theorem T for `K ≤ 2` (`CL3_nil`, `theoremT_one`, `theoremT_two`),
and the `r`-chain count (`TR_length`). The general three-point inequality TP3 (NOTE 3.2) is NOT
formalised; `CL3_of_TP3` reduces Theorem T to it.
-/

namespace TripleChain

/-- A point of `ℝ³`, coordinates indexed by the three roles `A, B, C`. -/
@[ext] structure Pt where
  a : ℝ
  b : ℝ
  c : ℝ

/-- Coordinatewise order on `ℝ³`. -/
def Pt.le (p q : Pt) : Prop := p.a ≤ q.a ∧ p.b ≤ q.b ∧ p.c ≤ q.c

theorem Pt.le_refl (p : Pt) : p.le p := ⟨le_rfl, le_rfl, le_rfl⟩

theorem Pt.le_trans {p q r : Pt} (h1 : p.le q) (h2 : q.le r) : p.le r :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

theorem Pt.le_antisymm {p q : Pt} (h1 : p.le q) (h2 : q.le p) : p = q := by
  ext
  · exact _root_.le_antisymm h1.1 h2.1
  · exact _root_.le_antisymm h1.2.1 h2.2.1
  · exact _root_.le_antisymm h1.2.2 h2.2.2

/-- `AND_u x = u x`. -/
def AND (u x : ℝ) : ℝ := u * x
/-- `OR_u x = u + (1 - u) x`. -/
def OR (u x : ℝ) : ℝ := u + (1 - u) * x

/-- The three roles (families) `A, B, C`. -/
inductive Role
  | A | B | C
  deriving DecidableEq

/-- The coordinate of a point belonging to a role. -/
def coord : Role → Pt → ℝ
  | .A, p => p.a
  | .B, p => p.b
  | .C, p => p.c

/-- `τ_X^u`: `OR_u` on the `X`-coordinate, `AND_u` on the other two. -/
def tau : Role → ℝ → Pt → Pt
  | .A, u, p => ⟨OR u p.a, AND u p.b, AND u p.c⟩
  | .B, u, p => ⟨AND u p.a, OR u p.b, AND u p.c⟩
  | .C, u, p => ⟨AND u p.a, AND u p.b, OR u p.c⟩

/-- `σ_u = (u, u, u)`. -/
def sig (u : ℝ) : Pt := ⟨u, u, u⟩

/-- The triple chain `T(w)`: `T() = ∅`,
`T(u, w') = {σ_u} ∪ τ_A^u T(w') ∪ τ_B^u T(w') ∪ τ_C^u T(w')` (as a list). -/
def T : List ℝ → List Pt
  | [] => []
  | u :: w => sig u :: ((T w).map (tau .A u) ++ (T w).map (tau .B u) ++ (T w).map (tau .C u))

/-- Weights in the open interval `(0,1)`. -/
def OpenW (w : List ℝ) : Prop := ∀ u ∈ w, 0 < u ∧ u < 1

/-- All coordinates in `(0,1)`. -/
def Interior (p : Pt) : Prop := 0 < p.a ∧ p.a < 1 ∧ 0 < p.b ∧ p.b < 1 ∧ 0 < p.c ∧ p.c < 1

theorem coord_sig (X : Role) (u : ℝ) : coord X (sig u) = u := by cases X <;> rfl

theorem le_coord {p q : Pt} (h : p.le q) (X : Role) : coord X p ≤ coord X q := by
  cases X
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem mem_T_cons {u : ℝ} {w : List ℝ} {p : Pt} :
    p ∈ T (u :: w) ↔ p = sig u ∨ ∃ X, ∃ q ∈ T w, p = tau X u q := by
  simp only [T, List.mem_cons, List.mem_append, List.mem_map]
  constructor
  · rintro (h | ((⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩))
    · exact Or.inl h
    · exact Or.inr ⟨.A, q, hq, rfl⟩
    · exact Or.inr ⟨.B, q, hq, rfl⟩
    · exact Or.inr ⟨.C, q, hq, rfl⟩
  · rintro (h | ⟨X, q, hq, rfl⟩)
    · exact Or.inl h
    · cases X
      · exact Or.inr (Or.inl (Or.inl ⟨q, hq, rfl⟩))
      · exact Or.inr (Or.inl (Or.inr ⟨q, hq, rfl⟩))
      · exact Or.inr (Or.inr ⟨q, hq, rfl⟩)

/-- **Paper Lemma 0 (count).** `|T(w)| = (3^K - 1)/2`, stated as `2|T(w)| + 1 = 3^K`. -/
theorem T_length (w : List ℝ) : 2 * (T w).length + 1 = 3 ^ w.length := by
  induction w with
  | nil => simp [T]
  | cons u w ih =>
    simp only [T, List.length_cons, List.length_append, List.length_map, pow_succ]
    omega

lemma AND_mem {u x : ℝ} (hu : 0 < u ∧ u < 1) (hx : 0 < x ∧ x < 1) :
    0 < AND u x ∧ AND u x < u := by
  unfold AND; constructor <;> nlinarith [hu.1, hu.2, hx.1, hx.2]

lemma OR_mem {u x : ℝ} (hu : 0 < u ∧ u < 1) (hx : 0 < x ∧ x < 1) :
    u < OR u x ∧ OR u x < 1 := by
  unfold OR; constructor <;> nlinarith [hu.1, hu.2, hx.1, hx.2]

/-- **Paper Lemma 0 (image structure).** A `τ_X^u`-image of an interior point has its
`X`-coordinate `> u` and the other two `< u`. -/
theorem tau_coord {u : ℝ} (hu : 0 < u ∧ u < 1) {p : Pt} (hp : Interior p) (X : Role) :
    u < coord X (tau X u p) ∧ ∀ Y, Y ≠ X → coord Y (tau X u p) < u := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  have a1 := AND_mem hu ⟨h1, h2⟩; have a2 := AND_mem hu ⟨h3, h4⟩; have a3 := AND_mem hu ⟨h5, h6⟩
  have o1 := OR_mem hu ⟨h1, h2⟩; have o2 := OR_mem hu ⟨h3, h4⟩; have o3 := OR_mem hu ⟨h5, h6⟩
  refine ⟨?_, fun Y hY => ?_⟩
  · cases X <;> simp only [coord, tau] <;> linarith
  · cases X <;> cases Y <;> simp only [coord, tau] <;> first | exact absurd rfl hY | linarith

theorem tau_interior {u : ℝ} (hu : 0 < u ∧ u < 1) {p : Pt} (hp : Interior p) (X : Role) :
    Interior (tau X u p) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  have a1 := AND_mem hu ⟨h1, h2⟩; have a2 := AND_mem hu ⟨h3, h4⟩; have a3 := AND_mem hu ⟨h5, h6⟩
  have o1 := OR_mem hu ⟨h1, h2⟩; have o2 := OR_mem hu ⟨h3, h4⟩; have o3 := OR_mem hu ⟨h5, h6⟩
  cases X <;> simp only [tau, Interior] <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [hu.1, hu.2]

/-- **Paper Lemma 0 (interior).** Every point of `T(w)` has all coordinates in `(0,1)`. -/
theorem T_interior {w : List ℝ} (hw : OpenW w) : ∀ p ∈ T w, Interior p := by
  induction w with
  | nil => simp [T]
  | cons u w ih =>
    have hu := hw u (by simp)
    have ih := ih (fun v hv => hw v (by simp [hv]))
    intro p hp
    rcases mem_T_cons.1 hp with rfl | ⟨X, q, hq, rfl⟩
    · exact ⟨hu.1, hu.2, hu.1, hu.2, hu.1, hu.2⟩
    · exact tau_interior hu (ih q hq) X

/-- `τ_X^u` reflects the coordinatewise order (`0 < u < 1`). -/
theorem tau_reflect {u : ℝ} (hu : 0 < u ∧ u < 1) {p q : Pt} (X : Role)
    (h : (tau X u p).le (tau X u q)) : p.le q := by
  have h1 : 0 < 1 - u := by linarith [hu.2]
  obtain ⟨ha, hb, hc⟩ := h
  cases X <;> simp only [tau, AND, OR] at ha hb hc <;>
    refine ⟨?_, ?_, ?_⟩ <;>
    first
      | exact le_of_mul_le_mul_left ha hu.1 | exact le_of_mul_le_mul_left hb hu.1
      | exact le_of_mul_le_mul_left hc hu.1
      | exact le_of_mul_le_mul_left (by linarith) h1

theorem tau_injective {u : ℝ} (hu : 0 < u ∧ u < 1) (X : Role) :
    Function.Injective (tau X u) := fun _ _ h =>
  Pt.le_antisymm (tau_reflect hu X (h ▸ Pt.le_refl _)) (tau_reflect hu X (h ▸ Pt.le_refl _))

/-- A role different from the given one. -/
def other : Role → Role
  | .A => .B
  | .B => .C
  | .C => .A

theorem other_ne (X : Role) : other X ≠ X := by cases X <;> decide

/-- **Paper Lemma 0 (antichain).** `T(w)` is an antichain for the coordinatewise order. -/
theorem T_antichain {w : List ℝ} (hw : OpenW w) :
    ∀ p ∈ T w, ∀ q ∈ T w, p.le q → p = q := by
  induction w with
  | nil => simp [T]
  | cons u w ih =>
    have hu := hw u (by simp)
    have hw' : OpenW w := fun v hv => hw v (by simp [hv])
    have ih := ih hw'
    have hint := T_interior hw'
    intro p hp q hq hle
    rcases mem_T_cons.1 hp with rfl | ⟨X, p', hp', rfl⟩ <;>
      rcases mem_T_cons.1 hq with rfl | ⟨Y, q', hq', rfl⟩
    · rfl
    · exfalso
      have := (tau_coord hu (hint q' hq') Y).2 (other Y) (other_ne Y)
      have h2 := le_coord hle (other Y)
      rw [coord_sig] at h2; linarith
    · exfalso
      have := (tau_coord hu (hint p' hp') X).1
      have h2 := le_coord hle X
      rw [coord_sig] at h2; linarith
    · by_cases hXY : X = Y
      · subst hXY
        rw [ih p' hp' q' hq' (tau_reflect hu X hle)]
      · exfalso
        have h1 := (tau_coord hu (hint p' hp') X).1
        have h2 := (tau_coord hu (hint q' hq') Y).2 X hXY
        have h3 := le_coord hle X
        linarith

/-- **Paper Lemma 0 (distinctness).** The list `T(w)` has no repetitions, so `T(w)` has exactly
`(3^K - 1)/2` distinct points. -/
theorem T_nodup {w : List ℝ} (hw : OpenW w) : (T w).Nodup := by
  induction w with
  | nil => simp [T]
  | cons u w ih =>
    have hu := hw u (by simp)
    have hw' : OpenW w := fun v hv => hw v (by simp [hv])
    have hint := T_interior hw'
    -- points of different pieces are distinct
    have sep : ∀ X Y, X ≠ Y → ∀ p ∈ T w, ∀ q ∈ T w, tau X u p ≠ tau Y u q := by
      intro X Y hXY p hp q hq h
      have h1 := (tau_coord hu (hint p hp) X).1
      have h2 := (tau_coord hu (hint q hq) Y).2 X hXY
      rw [h] at h1; linarith
    have hs : ∀ X, ∀ p ∈ T w, tau X u p ≠ sig u := by
      intro X p hp h
      have h1 := (tau_coord hu (hint p hp) X).1
      rw [h, coord_sig] at h1; exact lt_irrefl _ h1
    simp only [T]
    refine List.nodup_cons.2 ⟨?_, ?_⟩
    · intro hmem
      simp only [List.mem_append, List.mem_map] at hmem
      rcases hmem with (⟨q, hq, h⟩ | ⟨q, hq, h⟩) | ⟨q, hq, h⟩
      · exact hs _ q hq h
      · exact hs _ q hq h
      · exact hs _ q hq h
    · have n := ih hw'
      refine List.Nodup.append (List.Nodup.append (n.map (tau_injective hu _))
        (n.map (tau_injective hu _)) ?_) (n.map (tau_injective hu _)) ?_
      · intro x hx1 hx2
        simp only [List.mem_map] at hx1 hx2
        obtain ⟨p, hp, rfl⟩ := hx1; obtain ⟨q, hq, h⟩ := hx2
        exact sep _ _ (by decide) p hp q hq h.symm
      · intro x hx1 hx2
        simp only [List.mem_append, List.mem_map] at hx1 hx2
        obtain ⟨q, hq, rfl⟩ := hx2
        rcases hx1 with ⟨p, hp, h⟩ | ⟨p, hp, h⟩
        · exact sep _ _ (by decide) p hp q hq h
        · exact sep _ _ (by decide) p hp q hq h

open Classical in
/-- **Paper Lemma 0 (count, as a set).** -/
theorem T_card {w : List ℝ} (hw : OpenW w) : 2 * (T w).toFinset.card + 1 = 3 ^ w.length := by
  rw [List.toFinset_card_of_nodup (T_nodup hw)]; exact T_length w

/-! ## Families of sets as Boolean functions, product measure, attainment -/

/-- A family of subsets of `[K]`, encoded as a Boolean predicate on indicator vectors
(lists of length `K`; only lists of length `K` matter). -/
abbrev Fam := List Bool → Bool

/-- The product measure `μ_w(F) = Σ_{X ∈ F} ∏_{i∈X} w_i ∏_{i∉X} (1-w_i)`, written recursively by
conditioning on the first coordinate (`x_1 ∈ X` with probability `w_1`). -/
def mu : List ℝ → Fam → ℝ
  | [], f => if f [] then 1 else 0
  | u :: w, f => u * mu w (fun x => f (true :: x)) + (1 - u) * mu w (fun x => f (false :: x))

/-- Order on bits (`false ≤ true`). -/
def ble (a b : Bool) : Prop := a = true → b = true

/-- `F` is an up-set on `[K]`: closed under enlarging (indicator vectors of length `K`). -/
def IsUp (K : ℕ) (f : Fam) : Prop :=
  ∀ x y : List Bool, x.length = K → List.Forall₂ ble x y → f x = true → f y = true

/-- Common element of three sets given by indicator vectors. -/
def inter3 : List Bool → List Bool → List Bool → Bool
  | a :: x, b :: y, c :: z => (a && b && c) || inter3 x y z
  | _, _, _ => false

/-- `(F_A, F_B, F_C)` is 3-wise cross-intersecting on `[K]`. -/
def Cross3 (K : ℕ) (fA fB fC : Fam) : Prop :=
  ∀ x y z : List Bool, x.length = K → y.length = K → z.length = K →
    fA x = true → fB y = true → fC z = true → inter3 x y z = true

/-- The family `{X : x_1 ∈ X}`. -/
def headF : Fam := fun l => l.headD false

/-- `x_1 AND F'` (`F'` on the remaining coordinates). -/
def andF (g : Fam) : Fam
  | b :: l => b && g l
  | [] => false

/-- `x_1 OR F'`. -/
def orF (g : Fam) : Fam
  | b :: l => b || g l
  | [] => false

theorem mu_const (w : List ℝ) (c : Bool) : mu w (fun _ => c) = if c then 1 else 0 := by
  induction w with
  | nil => rfl
  | cons u w ih => cases c <;> simp_all [mu]

theorem mu_headF (u : ℝ) (w : List ℝ) : mu (u :: w) headF = u := by
  simp [mu, headF, mu_const]

theorem mu_andF (u : ℝ) (w : List ℝ) (g : Fam) : mu (u :: w) (andF g) = AND u (mu w g) := by
  simp [mu, andF, mu_const, AND]

theorem mu_orF (u : ℝ) (w : List ℝ) (g : Fam) : mu (u :: w) (orF g) = OR u (mu w g) := by
  simp [mu, orF, mu_const, OR]

theorem isUp_headF (K : ℕ) : IsUp (K + 1) headF := by
  intro x y _ h hx
  cases h with
  | nil => simp [headF] at hx
  | cons hb _ => exact hb hx

theorem isUp_andF {K : ℕ} {g : Fam} (hg : IsUp K g) : IsUp (K + 1) (andF g) := by
  intro x y hl h hx
  cases h with
  | nil => simp [andF] at hx
  | cons hb ht =>
    rename_i a b l1 l2
    simp only [andF, Bool.and_eq_true] at hx ⊢
    exact ⟨hb hx.1, hg l1 l2 (by simpa using hl) ht hx.2⟩

theorem isUp_orF {K : ℕ} {g : Fam} (hg : IsUp K g) : IsUp (K + 1) (orF g) := by
  intro x y hl h hx
  cases h with
  | nil => simp [orF] at hx
  | cons hb ht =>
    rename_i a b l1 l2
    simp only [orF, Bool.or_eq_true] at hx ⊢
    rcases hx with h1 | h1
    · exact Or.inl (hb h1)
    · exact Or.inr (hg l1 l2 (by simpa using hl) ht h1)

theorem cross3_head (K : ℕ) : Cross3 (K + 1) headF headF headF := by
  intro x y z hx hy hz h1 h2 h3
  match x, y, z, h1, h2, h3 with
  | true :: _, true :: _, true :: _, _, _, _ => simp [inter3]

/-- the step `(x OR A', x AND B', x AND C')` etc. preserves 3-wise cross-intersection -/
theorem cross3_tau {K : ℕ} {fA fB fC : Fam} (h : Cross3 K fA fB fC) :
    Cross3 (K + 1) (orF fA) (andF fB) (andF fC) ∧
    Cross3 (K + 1) (andF fA) (orF fB) (andF fC) ∧
    Cross3 (K + 1) (andF fA) (andF fB) (orF fC) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro x y z hx hy hz h1 h2 h3 <;>
  · match x, y, z, hx, hy, hz, h1, h2, h3 with
    | a :: x, b :: y, c :: z, hx, hy, hz, h1, h2, h3 =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hx hy hz
      simp only [orF, andF, Bool.and_eq_true, Bool.or_eq_true] at h1 h2 h3
      simp only [inter3, Bool.or_eq_true, Bool.and_eq_true]
      first
      | (rcases h1 with h1 | h1
         · exact Or.inl ⟨⟨h1, h2.1⟩, h3.1⟩
         · exact Or.inr (h x y z hx hy hz h1 h2.2 h3.2))
      | (rcases h2 with h2 | h2
         · exact Or.inl ⟨⟨h1.1, h2⟩, h3.1⟩
         · exact Or.inr (h x y z hx hy hz h1.2 h2 h3.2))
      | (rcases h3 with h3 | h3
         · exact Or.inl ⟨⟨h1.1, h2.1⟩, h3⟩
         · exact Or.inr (h x y z hx hy hz h1.2 h2.2 h3))

/-- **Paper Sec. 2, attainment (EXT_STEP2 (a)).** Every point of `T(w)` is the measure vector
`(μ F_A, μ F_B, μ F_C)` of a 3-wise cross-intersecting triple of up-sets on `[K]`, `K = |w|`,
under the product measure `μ_w` (lex construction: `σ_u ← (x,x,x)`,
`τ_C^u(a,b,c) ← (x AND A', x AND B', x OR C')`, and symmetrically). No hypothesis on `w` is needed. -/
theorem T_attained (w : List ℝ) : ∀ p ∈ T w, ∃ fA fB fC : Fam,
    IsUp w.length fA ∧ IsUp w.length fB ∧ IsUp w.length fC ∧ Cross3 w.length fA fB fC ∧
    mu w fA = p.a ∧ mu w fB = p.b ∧ mu w fC = p.c := by
  induction w with
  | nil => simp [T]
  | cons u w ih =>
    intro p hp
    rcases mem_T_cons.1 hp with rfl | ⟨X, q, hq, rfl⟩
    · exact ⟨headF, headF, headF, isUp_headF _, isUp_headF _, isUp_headF _, cross3_head _,
        mu_headF u w, mu_headF u w, mu_headF u w⟩
    · obtain ⟨fA, fB, fC, hA, hB, hC, hX, ha, hb, hc⟩ := ih q hq
      have hc3 := cross3_tau hX
      cases X
      · exact ⟨orF fA, andF fB, andF fC, isUp_orF hA, isUp_andF hB, isUp_andF hC, hc3.1,
          by simp [mu_orF, ha, tau], by simp [mu_andF, hb, tau], by simp [mu_andF, hc, tau]⟩
      · exact ⟨andF fA, orF fB, andF fC, isUp_andF hA, isUp_orF hB, isUp_andF hC, hc3.2.1,
          by simp [mu_andF, ha, tau], by simp [mu_orF, hb, tau], by simp [mu_andF, hc, tau]⟩
      · exact ⟨andF fA, andF fB, orF fC, isUp_andF hA, isUp_andF hB, isUp_orF hC, hc3.2.2,
          by simp [mu_andF, ha, tau], by simp [mu_andF, hb, tau], by simp [mu_orF, hc, tau]⟩

/-! ## Section reduction, Lemma C, Lemma E -/

/-- `g_u(t1,t2,t3)` of NOTE 3.1:
`a = u min(t2_a,t3_a) + q min(t1_a,t2_a,t3_a)`, `b = u min(t1_b,t3_b) + q min(t1_b,t2_b,t3_b)`,
`c = u min(t1_c,t2_c) + q min(t1_c,t2_c,t3_c)`, `q = 1 - u`. -/
def g (u : ℝ) (t1 t2 t3 : Pt) : Pt :=
  ⟨u * min t2.a t3.a + (1 - u) * min t1.a (min t2.a t3.a),
   u * min t1.b t3.b + (1 - u) * min t1.b (min t2.b t3.b),
   u * min t1.c t2.c + (1 - u) * min t1.c (min t2.c t3.c)⟩

lemma AND_min {v : ℝ} (hv : 0 ≤ v) (x y : ℝ) : AND v (min x y) = min (AND v x) (AND v y) := by
  unfold AND; exact mul_min_of_nonneg x y hv

lemma OR_min {v : ℝ} (hv : v ≤ 1) (x y : ℝ) : OR v (min x y) = min (OR v x) (OR v y) := by
  unfold OR; rw [mul_min_of_nonneg x y (by linarith), min_add_add_left]

/-- **Paper Lemma C.** `g_u` commutes with `τ_X^v` (`0 ≤ v ≤ 1`, any `u`). -/
theorem lemmaC (u : ℝ) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (X : Role) (t1 t2 t3 : Pt) :
    g u (tau X v t1) (tau X v t2) (tau X v t3) = tau X v (g u t1 t2 t3) := by
  cases X <;> simp only [g, tau, ← AND_min hv0, ← OR_min hv1] <;> ext <;> simp only [AND, OR] <;> ring

/-- Coordinates in `[0,1]`. -/
def Unit (p : Pt) : Prop := 0 ≤ p.a ∧ p.a ≤ 1 ∧ 0 ≤ p.b ∧ p.b ≤ 1 ∧ 0 ≤ p.c ∧ p.c ≤ 1

/-- **Paper Lemma E (exchange).** For `v ≤ u` (no sign condition needed) and `p ∈ [0,1]³`,
`τ_X^v τ_Y^u p ≤ τ_X^u τ_Y^v p` coordinatewise (any roles `X, Y`). -/
theorem lemmaE {u v : ℝ} (hvu : v ≤ u) (X Y : Role) {p : Pt} (hp : Unit p) :
    (tau X v (tau Y u p)).le (tau X u (tau Y v p)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  cases X <;> cases Y <;> simp only [Pt.le, tau, AND, OR] <;>
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [mul_nonneg (sub_nonneg.2 hvu) h1, mul_nonneg (sub_nonneg.2 hvu) h3,
      mul_nonneg (sub_nonneg.2 hvu) h5, mul_nonneg (sub_nonneg.2 hvu) (sub_nonneg.2 h2),
      mul_nonneg (sub_nonneg.2 hvu) (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 hvu) (sub_nonneg.2 h6)]

/-- Degenerate points `e_A = (0,1,1)`, `e_B = (1,0,1)`, `e_C = (1,1,0)`. -/
def eA : Pt := ⟨0, 1, 1⟩
def eB : Pt := ⟨1, 0, 1⟩
def eC : Pt := ⟨1, 1, 0⟩

/-- `T^(w) = T(w) ∪ {e_A, e_B, e_C}`. -/
def That (w : List ℝ) : List Pt := T w ++ [eA, eB, eC]

/-- Weights in the closed interval `[0,1]`. -/
def ClosedW (w : List ℝ) : Prop := ∀ u ∈ w, 0 ≤ u ∧ u ≤ 1

/-- `CL3(w)`: every 3-wise cross-intersecting triple of up-sets on `[K]` has measure vector
dominated by a point of `T^(w)`. -/
def CL3 (w : List ℝ) : Prop :=
  ∀ fA fB fC : Fam, IsUp w.length fA → IsUp w.length fB → IsUp w.length fC →
    Cross3 w.length fA fB fC → ∃ t ∈ That w, (Pt.mk (mu w fA) (mu w fB) (mu w fC)).le t

/-- `TP3(u; w')`: `g_u(t1,t2,t3)` is dominated by a point of `T^(u,w')` for `t_i ∈ T^(w')`. -/
def TP3 (u : ℝ) (w : List ℝ) : Prop :=
  ∀ t1 ∈ That w, ∀ t2 ∈ That w, ∀ t3 ∈ That w, ∃ s ∈ That (u :: w), (g u t1 t2 t3).le s

theorem mu_mono : ∀ (w : List ℝ), ClosedW w → ∀ f h : Fam,
    (∀ x : List Bool, x.length = w.length → f x = true → h x = true) → mu w f ≤ mu w h
  | [], _, f, h, H => by
    have := H [] rfl
    simp only [mu]; split_ifs <;> simp_all
  | u :: w, hw, f, h, H => by
    have hu := hw u (by simp)
    have hw' : ClosedW w := fun v hv => hw v (by simp [hv])
    simp only [mu]
    have e1 := mu_mono w hw' (fun x => f (true :: x)) (fun x => h (true :: x))
      (fun x hx => H _ (by simp [hx]))
    have e2 := mu_mono w hw' (fun x => f (false :: x)) (fun x => h (false :: x))
      (fun x hx => H _ (by simp [hx]))
    have := mul_le_mul_of_nonneg_left e1 hu.1
    have := mul_le_mul_of_nonneg_left e2 (sub_nonneg.2 hu.2)
    linarith

theorem mu_nil_le (f : Fam) : mu [] f ≤ 1 := by simp only [mu]; split_ifs <;> norm_num

theorem mu_le_one : ∀ (w : List ℝ), ClosedW w → ∀ f : Fam, mu w f ≤ 1 := by
  intro w hw f
  have := mu_mono w hw f (fun _ => true) (fun _ _ _ => rfl)
  rw [mu_const] at this; simpa using this

theorem mu_nonneg : ∀ (w : List ℝ), ClosedW w → ∀ f : Fam, 0 ≤ mu w f := by
  intro w hw f
  have := mu_mono w hw (fun _ => false) f (fun _ _ h => by simp at h)
  rw [mu_const] at this; simpa using this

/-- Base case `CL3()`. -/
theorem CL3_nil : CL3 [] := by
  intro fA fB fC _ _ _ hX
  have key : ¬ (fA [] = true ∧ fB [] = true ∧ fC [] = true) := by
    rintro ⟨h1, h2, h3⟩
    have := hX [] [] [] rfl rfl rfl h1 h2 h3
    simp [inter3] at this
  have hA := mu_nil_le fA; have hB := mu_nil_le fB; have hC := mu_nil_le fC
  by_cases h1 : fA [] = true
  · by_cases h2 : fB [] = true
    · have h3 : fC [] = false := by simpa [h1, h2] using key
      refine ⟨eC, by simp [That, T], hA, hB, ?_⟩
      simp [mu, h3, eC]
    · refine ⟨eB, by simp [That, T], hA, ?_, hC⟩
      simp [mu, h2, eB]
  · refine ⟨eA, by simp [That, T], ?_, hB, hC⟩
    simp [mu, h1, eA]

theorem forall2_ble_refl (l : List Bool) : List.Forall₂ ble l l := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons a l ih => exact List.Forall₂.cons (fun h => h) ih

theorem isUp_sec {K : ℕ} {f : Fam} (hf : IsUp (K + 1) f) (b : Bool) :
    IsUp K (fun x => f (b :: x)) := fun x y hx hxy h =>
  hf (b :: x) (b :: y) (by simp [hx]) (List.Forall₂.cons (fun h => h) hxy) h

theorem sec_mono {K : ℕ} {f : Fam} (hf : IsUp (K + 1) f) (x : List Bool) (hx : x.length = K)
    (h : f (false :: x) = true) : f (true :: x) = true :=
  hf (false :: x) (true :: x) (by simp [hx]) (List.Forall₂.cons (fun _ => rfl) (forall2_ble_refl x)) h

/-- **Paper Lemma 3.1 (section reduction).** For `0 ≤ u ≤ 1` and weights `w'` in `[0,1]`:
`CL3(w')` and `TP3(u; w')` imply `CL3(u, w')`. -/
theorem section_reduction {u : ℝ} {w : List ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hw : ClosedW w)
    (hCL : CL3 w) (hTP : TP3 u w) : CL3 (u :: w) := by
  intro fA fB fC hA hB hC hX
  simp only [List.length_cons] at hA hB hC hX
  set K := w.length
  -- the three section triples
  have X1 : Cross3 K (fun x => fA (false :: x)) (fun x => fB (true :: x)) (fun x => fC (true :: x)) := by
    intro x y z hx hy hz h1 h2 h3
    have := hX _ _ _ (by simp [hx]) (by simp [hy]) (by simp [hz]) h1 h2 h3
    simpa [inter3] using this
  have X2 : Cross3 K (fun x => fA (true :: x)) (fun x => fB (false :: x)) (fun x => fC (true :: x)) := by
    intro x y z hx hy hz h1 h2 h3
    have := hX _ _ _ (by simp [hx]) (by simp [hy]) (by simp [hz]) h1 h2 h3
    simpa [inter3] using this
  have X3 : Cross3 K (fun x => fA (true :: x)) (fun x => fB (true :: x)) (fun x => fC (false :: x)) := by
    intro x y z hx hy hz h1 h2 h3
    have := hX _ _ _ (by simp [hx]) (by simp [hy]) (by simp [hz]) h1 h2 h3
    simpa [inter3] using this
  obtain ⟨t1, ht1, d1⟩ := hCL _ _ _ (isUp_sec hA false) (isUp_sec hB true) (isUp_sec hC true) X1
  obtain ⟨t2, ht2, d2⟩ := hCL _ _ _ (isUp_sec hA true) (isUp_sec hB false) (isUp_sec hC true) X2
  obtain ⟨t3, ht3, d3⟩ := hCL _ _ _ (isUp_sec hA true) (isUp_sec hB true) (isUp_sec hC false) X3
  obtain ⟨s, hs, hgs⟩ := hTP t1 ht1 t2 ht2 t3 ht3
  refine ⟨s, hs, Pt.le_trans ?_ hgs⟩
  have mA := mu_mono w hw _ _ (sec_mono hA)
  have mB := mu_mono w hw _ _ (sec_mono hB)
  have mC := mu_mono w hw _ _ (sec_mono hC)
  simp only [Pt.le] at d1 d2 d3
  have hq : 0 ≤ 1 - u := by linarith [hu.2]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [mu, g]
  · apply add_le_add
    · exact mul_le_mul_of_nonneg_left (le_min d2.1 d3.1) hu.1
    · exact mul_le_mul_of_nonneg_left (le_min d1.1 (le_min (mA.trans d2.1) (mA.trans d3.1))) hq
  · apply add_le_add
    · exact mul_le_mul_of_nonneg_left (le_min d1.2.1 d3.2.1) hu.1
    · exact mul_le_mul_of_nonneg_left (le_min (mB.trans d1.2.1) (le_min d2.2.1 (mB.trans d3.2.1))) hq
  · apply add_le_add
    · exact mul_le_mul_of_nonneg_left (le_min d1.2.2 d2.2.2) hu.1
    · exact mul_le_mul_of_nonneg_left (le_min (mC.trans d1.2.2) (le_min (mC.trans d2.2.2) d3.2.2)) hq

/-- **Paper Theorem T, conditional form (induction of NOTE 3.1).** If `TP3(w_i; w_{i+1},…,w_K)` holds
for every `i` (and the weights are in `[0,1]`) then `CL3(w)`. -/
theorem CL3_of_TP3 : ∀ w : List ℝ, ClosedW w →
    (∀ (l₁ l₂ : List ℝ) (u : ℝ), w = l₁ ++ u :: l₂ → TP3 u l₂) → CL3 w
  | [], _, _ => CL3_nil
  | u :: w, hw, H => by
    have hw' : ClosedW w := fun v hv => hw v (by simp [hv])
    refine section_reduction (hw u (by simp)) hw' (CL3_of_TP3 w hw' ?_) (H [] w u rfl)
    intro l₁ l₂ v h
    exact H (u :: l₁) l₂ v (by simp [h])

/-- `TP3(u; ())` for `0 ≤ u ≤ 1` (the 27 degenerate triples). -/
theorem TP3_nil {u : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) : TP3 u [] := by
  have h0 := hu.1; have h1 := hu.2
  intro t1 ht1 t2 ht2 t3 ht3
  simp only [That, T, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ht1 ht2 ht3
  simp only [That, T, List.map_nil, List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  rcases ht1 with rfl | rfl | rfl <;> rcases ht2 with rfl | rfl | rfl <;> rcases ht3 with rfl | rfl | rfl <;>
  simp [g, Pt.le, eA, eB, eC, sig] <;> simp [h0, h1]


set_option linter.unusedSimpArgs false in
/-- `TP3(u; v)` for `0 ≤ v ≤ u ≤ 1` (64 triples). -/
theorem TP3_single {u v : ℝ} (hv0 : 0 ≤ v) (hvu : v ≤ u) (hu1 : u ≤ 1) : TP3 u [v] := by
  have hv1 : v ≤ 1 := hvu.trans hu1
  have hu0 : 0 ≤ u := hv0.trans hvu
  have m1 : min v 1 = v := min_eq_left hv1
  have m2 : min 1 v = v := min_eq_right hv1
  have m3 : min 0 v = 0 := min_eq_left hv0
  have m4 : min v 0 = 0 := min_eq_right hv0
  have f1 : u * v + (1 - u) * v ≤ u := by linarith
  have f2 : u * v ≤ u := by nlinarith
  have f3 : 0 ≤ u * v := by positivity
  have f4 : 0 ≤ u + (1 - u) * v := by nlinarith
  have f5 : u + (1 - u) * v ≤ 1 := by nlinarith
  have f6 : u * v + (1 - u) * v ≤ 1 := by linarith
  intro t1 ht1 t2 ht2 t3 ht3
  simp only [That, T, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at ht1 ht2 ht3
  simp only [That, T, List.map_cons, List.map_nil, List.append_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  rcases ht1 with rfl | rfl | rfl | rfl <;> rcases ht2 with rfl | rfl | rfl | rfl <;>
    rcases ht3 with rfl | rfl | rfl | rfl <;>
  simp [g, Pt.le, eA, eB, eC, sig, tau, AND, OR, m1, m2, m3, m4, min_self] <;> simp [f1, f2, f3, f4, f5, f6, hu0, hv0, hv1, hu1]


/-- **Paper Theorem T, case `K = 1`.** For `0 ≤ u ≤ 1`, every 3-wise cross-intersecting triple of
up-sets on `[1]` has measure vector dominated by a point of `T^(u) = {σ_u, e_A, e_B, e_C}`. -/
theorem theoremT_one {u : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) : CL3 [u] :=
  section_reduction hu (by simp [ClosedW]) CL3_nil (TP3_nil hu)

/-- **Paper Theorem T, case `K = 2`** ("no cap if `K ≤ 2`"). For `0 ≤ w_2 ≤ w_1 ≤ 1`, every 3-wise
cross-intersecting triple of up-sets on `[2]` has measure vector dominated by a point of `T^(w_1, w_2)`. -/
theorem theoremT_two {u v : ℝ} (hv0 : 0 ≤ v) (hvu : v ≤ u) (hu1 : u ≤ 1) : CL3 [u, v] :=
  section_reduction ⟨hv0.trans hvu, hu1⟩ (by simp [ClosedW]; exact ⟨hv0, hvu.trans hu1⟩)
    (theoremT_one ⟨hv0, hvu.trans hu1⟩) (TP3_single hv0 hvu hu1)

/-! ## The `r`-chain (NOTE sec. 7.1): point count -/

/-- `τ_i^u` on `ℝ^r`: `OR_u` on coordinate `i`, `AND_u` elsewhere. -/
def tauR {r : ℕ} (i : Fin r) (u : ℝ) (p : Fin r → ℝ) : Fin r → ℝ :=
  fun j => if j = i then OR u (p j) else AND u (p j)

/-- The `r`-chain `T_r(u, w') = {(u,…,u)} ∪ ⋃_i τ_i^u T_r(w')`, `T_r() = ∅`. -/
def TR (r : ℕ) : List ℝ → List (Fin r → ℝ)
  | [] => []
  | u :: w => (fun _ => u) :: (List.finRange r).flatMap (fun i => (TR r w).map (tauR i u))

/-- **NOTE sec. 7.1 (count).** The `r`-chain list has `(r^K - 1)/(r - 1)` entries, stated as
`(r - 1)|T_r(w)| + 1 = r^K` (`r ≥ 1`). -/
theorem TR_length {r : ℕ} (hr : 1 ≤ r) (w : List ℝ) : (r - 1) * (TR r w).length + 1 = r ^ w.length := by
  induction w with
  | nil => simp [TR]
  | cons u w ih =>
    have hlen : (TR r (u :: w)).length = 1 + r * (TR r w).length := by
      simp [TR, List.length_flatMap, List.length_finRange]; ring
    rw [hlen, List.length_cons, pow_succ, ← ih]
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring

end TripleChain

#print axioms TripleChain.T_length
#print axioms TripleChain.T_card
#print axioms TripleChain.T_nodup
#print axioms TripleChain.T_antichain
#print axioms TripleChain.T_interior
#print axioms TripleChain.tau_coord
#print axioms TripleChain.T_attained
#print axioms TripleChain.lemmaC
#print axioms TripleChain.lemmaE
#print axioms TripleChain.section_reduction
#print axioms TripleChain.CL3_of_TP3
#print axioms TripleChain.theoremT_one
#print axioms TripleChain.theoremT_two
#print axioms TripleChain.TR_length
