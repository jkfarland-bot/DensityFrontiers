import Mathlib

/-!
# The triple chain (paper 2, three-set frontier; source lanesC/D2 NOTE sec. 2-3, STEP1, EXT_STEP2 (a))

Points are `Pt = ℝ³`; families of subsets of `[K]` are Boolean predicates on indicator lists of length
`K`; the product measure `μ_w` is defined by conditioning on the first coordinate.
Main results: Lemma 0 (`T_length`, `T_card`, `T_nodup`, `T_antichain`, `T_interior`, `tau_coord`),
attainment (`T_attained`), Lemma C (`lemmaC`), Lemma E (`lemmaE`), section reduction
(`section_reduction`, `CL3_of_TP3`), Theorem T for `K ≤ 2` (`CL3_nil`, `theoremT_one`, `theoremT_two`),
the `r`-chain count (`TR_length`), and the general case: Lemma D3 (`D3_holds`), Lemma R2 (`R2_ineq`),
Lemma R1 (`c1_AB`, `c1_CA`, `c1_CB`), TP3 (`TP3_general`, by induction on `|w'|`) and Theorem T for all `K`
(`theoremT`: weights in `(0,1)`, decreasing, `w_3 ≤ 1/2`).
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


/-! ## The general three-point inequality TP3 (NOTE 3.2; STEP6, STEP9, STEP10, STEP11)

Proof by induction on `|w'|` with the leading weight `u` fixed: Lemma D3 (drop-subadditivity, STEP9),
Lemma R2 (observer, STEP10 (a)), Lemma R1 (STEP9) and the cases Z, D2, S, D1-same, L, L1 of STEP6.
The `S_3` symmetry is realised by the cyclic rotation `rot` and the transposition `swp` of coordinates. -/

/-- `p` is dominated by a point of `T^(w)`. -/
def Dom (w : List ℝ) (p : Pt) : Prop := ∃ s ∈ That w, p.le s

theorem Dom.mono {w : List ℝ} {p q : Pt} (h : p.le q) (hq : Dom w q) : Dom w p := by
  obtain ⟨s, hs, h'⟩ := hq; exact ⟨s, hs, Pt.le_trans h h'⟩

/-- The degenerate point matching a role: `e_A, e_B, e_C`. -/
def eR : Role → Pt
  | .A => eA
  | .B => eB
  | .C => eC

theorem eR_mem (w : List ℝ) (Y : Role) : eR Y ∈ That w := by cases Y <;> simp [That, eR]

theorem mem_That {w : List ℝ} {p : Pt} : p ∈ That w ↔ p ∈ T w ∨ ∃ Y, p = eR Y := by
  simp only [That, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl h
    · exact Or.inr ⟨.A, h⟩
    · exact Or.inr ⟨.B, h⟩
    · exact Or.inr ⟨.C, h⟩
  · rintro (h | ⟨Y, rfl⟩)
    · exact Or.inl h
    · cases Y <;> simp [eR]

theorem That_of_T {w : List ℝ} {p : Pt} (h : p ∈ T w) : p ∈ That w := List.mem_append_left _ h
theorem dom_of_mem {w : List ℝ} {p : Pt} (h : p ∈ That w) : Dom w p := ⟨p, h, Pt.le_refl p⟩
theorem dom_of_T {w : List ℝ} {p : Pt} (h : p ∈ T w) : Dom w p := dom_of_mem (That_of_T h)
theorem sig_T (u : ℝ) (w : List ℝ) : sig u ∈ T (u :: w) := by simp [T]
theorem tau_T {X : Role} {u : ℝ} {w : List ℝ} {q : Pt} (h : q ∈ T w) : tau X u q ∈ T (u :: w) :=
  mem_T_cons.2 (Or.inr ⟨X, q, h, rfl⟩)
theorem dom_sig {u : ℝ} {w : List ℝ} {p : Pt} (h : p.le (sig u)) : Dom (u :: w) p :=
  ⟨sig u, That_of_T (sig_T u w), h⟩
theorem domA {w : List ℝ} {p : Pt} (ha : p.a ≤ 0) (hb : p.b ≤ 1) (hc : p.c ≤ 1) : Dom w p :=
  ⟨eA, eR_mem w .A, ha, hb, hc⟩

theorem tau_eR (X : Role) (u : ℝ) : tau X u (eR X) = sig u := by
  cases X <;> simp [tau, eR, eA, eB, eC, sig, AND, OR]

theorem T_cons_tau {v : ℝ} {w : List ℝ} {p : Pt} (h : p ∈ T (v :: w)) :
    ∃ X, ∃ s ∈ That w, p = tau X v s := by
  rcases mem_T_cons.1 h with rfl | ⟨X, q, hq, rfl⟩
  · exact ⟨.A, eA, eR_mem w .A, (tau_eR .A v).symm⟩
  · exact ⟨X, q, That_of_T hq, rfl⟩

theorem tau_eR_le {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) {X Y : Role} (h : X ≠ Y) :
    (tau X v (eR Y)).le (eR Y) := by
  cases X <;> cases Y <;> simp only [ne_eq, not_true_eq_false, reduceCtorEq, not_false_eq_true] at h <;>
    simp only [Pt.le, tau, eR, eA, eB, eC, AND, OR] <;> refine ⟨?_, ?_, ?_⟩ <;> nlinarith

theorem eR_unit (Y : Role) : Unit (eR Y) := by
  cases Y <;> simp only [Unit, eR, eA, eB, eC] <;> norm_num

theorem That_unit {w : List ℝ} (hw : OpenW w) {p : Pt} (h : p ∈ That w) : Unit p := by
  rcases mem_That.1 h with h | ⟨Y, rfl⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := T_interior hw p h
    exact ⟨h1.le, h2.le, h3.le, h4.le, h5.le, h6.le⟩
  · exact eR_unit Y

theorem tau_mono {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (X : Role) {p q : Pt} (h : p.le q) :
    (tau X v p).le (tau X v q) := by
  obtain ⟨ha, hb, hc⟩ := h
  have h1 : 0 ≤ 1 - v := by linarith
  have := mul_le_mul_of_nonneg_left ha hv0; have := mul_le_mul_of_nonneg_left hb hv0
  have := mul_le_mul_of_nonneg_left hc hv0; have := mul_le_mul_of_nonneg_left ha h1
  have := mul_le_mul_of_nonneg_left hb h1; have := mul_le_mul_of_nonneg_left hc h1
  cases X <;> simp only [Pt.le, tau, AND, OR] <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem tau_unit {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (X : Role) {p : Pt} (hp : Unit p) :
    Unit (tau X v p) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  cases X <;> simp only [Unit, tau, AND, OR] <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- `τ_X^v` maps `down T^(w)` into `down T^(v, w)`. -/
theorem dom_tau {v : ℝ} {w : List ℝ} {p : Pt} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (X : Role)
    (h : Dom w p) : Dom (v :: w) (tau X v p) := by
  obtain ⟨s, hs, hle⟩ := h
  refine Dom.mono (tau_mono hv0 hv1 X hle) ?_
  rcases mem_That.1 hs with hT | ⟨Y, rfl⟩
  · exact dom_of_T (tau_T hT)
  · by_cases hXY : X = Y
    · subst hXY; rw [tau_eR]; exact dom_sig (Pt.le_refl _)
    · exact Dom.mono (tau_eR_le hv0 hv1 hXY) (dom_of_mem (eR_mem _ Y))

/-- The lift of STEP6 Case S (uses Lemma E): for `0 ≤ v ≤ u ≤ 1`, `τ_X^v` maps `down T^(u, w'')`
into `down T^(u, v, w'')`. -/
theorem dom_lift {u v : ℝ} {w : List ℝ} {p : Pt} (hv0 : 0 ≤ v) (hvu : v ≤ u) (hu1 : u ≤ 1)
    (hw : OpenW w) (X : Role) (h : Dom (u :: w) p) : Dom (u :: v :: w) (tau X v p) := by
  obtain ⟨s, hs, hle⟩ := h
  refine Dom.mono (tau_mono hv0 (hvu.trans hu1) X hle) ?_
  rcases mem_That.1 hs with hT | ⟨Y, rfl⟩
  · rcases mem_T_cons.1 hT with rfl | ⟨Y, r, hr, rfl⟩
    · rw [← tau_eR X u]
      refine Dom.mono (lemmaE hvu X X (eR_unit X)) ?_
      rw [tau_eR]; exact dom_of_T (tau_T (sig_T v w))
    · refine Dom.mono (lemmaE hvu X Y (That_unit hw (That_of_T hr))) ?_
      exact dom_of_T (tau_T (tau_T hr))
  · by_cases hXY : X = Y
    · subst hXY; rw [tau_eR]; exact dom_sig ⟨hvu, hvu, hvu⟩
    · exact Dom.mono (tau_eR_le hv0 (hvu.trans hu1) hXY) (dom_of_mem (eR_mem _ Y))

/-! ### Symmetries: rotation and transposition of the coordinates -/

/-- Cyclic rotation `(a,b,c) ↦ (b,c,a)`. -/
def rot (p : Pt) : Pt := ⟨p.b, p.c, p.a⟩
def rotR : Role → Role
  | .A => .C
  | .B => .A
  | .C => .B

theorem rot_tau (X : Role) (u : ℝ) (p : Pt) : rot (tau X u p) = tau (rotR X) u (rot p) := by
  cases X <;> rfl

theorem rot_T {w : List ℝ} : ∀ p ∈ T w, rot p ∈ T w := by
  induction w with
  | nil => simp [T]
  | cons u w ih =>
    intro p hp
    rcases mem_T_cons.1 hp with rfl | ⟨X, q, hq, rfl⟩
    · exact sig_T u w
    · rw [rot_tau]; exact tau_T (ih q hq)

theorem rot_That {w : List ℝ} {p : Pt} (h : p ∈ That w) : rot p ∈ That w := by
  rcases mem_That.1 h with h | ⟨Y, rfl⟩
  · exact That_of_T (rot_T p h)
  · cases Y
    · exact eR_mem w .C
    · exact eR_mem w .A
    · exact eR_mem w .B

theorem dom_rot {w : List ℝ} {p : Pt} (h : Dom w p) : Dom w (rot p) := by
  obtain ⟨s, hs, h1, h2, h3⟩ := h
  exact ⟨rot s, rot_That hs, h2, h3, h1⟩

theorem g_rot (u : ℝ) (t1 t2 t3 : Pt) : g u (rot t2) (rot t3) (rot t1) = rot (g u t1 t2 t3) := by
  simp only [g, rot, Pt.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ac_rfl

/-- Reading a configuration through the rotation. -/
theorem rot_cfg {W : List ℝ} {u : ℝ} {t1 t2 t3 : Pt} (h : Dom W (g u (rot t2) (rot t3) (rot t1))) :
    Dom W (g u t1 t2 t3) := by
  rw [g_rot] at h
  exact dom_rot (dom_rot h)

/-- Transposition `(a,b,c) ↦ (a,c,b)`. -/
def swp (p : Pt) : Pt := ⟨p.a, p.c, p.b⟩
def swpR : Role → Role
  | .A => .A
  | .B => .C
  | .C => .B

theorem swp_tau (X : Role) (u : ℝ) (p : Pt) : swp (tau X u p) = tau (swpR X) u (swp p) := by
  cases X <;> rfl

theorem swp_T {w : List ℝ} : ∀ p ∈ T w, swp p ∈ T w := by
  induction w with
  | nil => simp [T]
  | cons u w ih =>
    intro p hp
    rcases mem_T_cons.1 hp with rfl | ⟨X, q, hq, rfl⟩
    · exact sig_T u w
    · rw [swp_tau]; exact tau_T (ih q hq)

theorem swp_That {w : List ℝ} {p : Pt} (h : p ∈ That w) : swp p ∈ That w := by
  rcases mem_That.1 h with h | ⟨Y, rfl⟩
  · exact That_of_T (swp_T p h)
  · cases Y
    · exact eR_mem w .A
    · exact eR_mem w .C
    · exact eR_mem w .B

theorem dom_swp {w : List ℝ} {p : Pt} (h : Dom w p) : Dom w (swp p) := by
  obtain ⟨s, hs, h1, h2, h3⟩ := h
  exact ⟨swp s, swp_That hs, h1, h3, h2⟩

theorem g_swp (u : ℝ) (t1 t2 t3 : Pt) : g u (swp t1) (swp t3) (swp t2) = swp (g u t1 t2 t3) := by
  simp only [g, swp, Pt.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [min_comm t3.a t2.a]
  · rw [min_comm t3.c t2.c]
  · rw [min_comm t3.b t2.b]

/-! ### Fact P1 and Lemma D3 -/

/-- **Fact P1 (STEP9).** For weights in `(0, 1/2]`, every point of `T(w)` has all pairwise
coordinate sums `≤ 1`. -/
theorem T_pairs {w : List ℝ} (hw : ∀ x ∈ w, 0 < x ∧ x ≤ 1 / 2) :
    ∀ p ∈ T w, p.a + p.b ≤ 1 ∧ p.b + p.c ≤ 1 ∧ p.a + p.c ≤ 1 := by
  induction w with
  | nil => simp [T]
  | cons u w ih =>
    have hu := hw u (by simp)
    have hw' : ∀ x ∈ w, 0 < x ∧ x ≤ 1 / 2 := fun x hx => hw x (by simp [hx])
    have hwo : OpenW w := fun x hx => ⟨(hw' x hx).1, by linarith [(hw' x hx).2]⟩
    intro p hp
    rcases mem_T_cons.1 hp with rfl | ⟨X, q, hq, rfl⟩
    · simp only [sig]; refine ⟨by linarith, by linarith, by linarith⟩
    · obtain ⟨h1, h2, h3⟩ := ih hw' q hq
      obtain ⟨i1, i2, i3, i4, i5, i6⟩ := T_interior hwo q hq
      have e : 0 ≤ 1 - 2 * u := by linarith
      have u0 := hu.1.le
      cases X <;> simp only [tau, AND, OR] <;> refine ⟨?_, ?_, ?_⟩ <;>
        nlinarith [mul_nonneg u0 (by linarith : (0:ℝ) ≤ 1 - q.a - q.b),
          mul_nonneg u0 (by linarith : (0:ℝ) ≤ 1 - q.b - q.c),
          mul_nonneg u0 (by linarith : (0:ℝ) ≤ 1 - q.a - q.c),
          mul_nonneg e (by linarith : (0:ℝ) ≤ 1 - q.a), mul_nonneg e (by linarith : (0:ℝ) ≤ 1 - q.b),
          mul_nonneg e (by linarith : (0:ℝ) ≤ 1 - q.c)]

theorem That_bc {w : List ℝ} (hw : ∀ x ∈ w, 0 < x ∧ x ≤ 1 / 2) {p : Pt} (h : p ∈ That w) :
    p.b + p.c ≤ 1 ∨ p.a = 0 := by
  rcases mem_That.1 h with h | ⟨Y, rfl⟩
  · exact Or.inl (T_pairs hw p h).2.1
  · cases Y <;> simp [eR, eA, eB, eC]

/-- Statement of Lemma D3 for a weight list. -/
def D3 (w : List ℝ) : Prop :=
  ∀ s ∈ That w, ∀ t ∈ That w, 1 < s.b + t.b → s.c + t.c ≤ 1 →
    Dom w ⟨min s.a t.a, s.b + t.b - 1, s.c + t.c⟩

/-- Mirror form D3* (by the transposition `b ↔ c`). -/
theorem D3_mirror {w : List ℝ} (hD : D3 w) :
    ∀ s ∈ That w, ∀ t ∈ That w, 1 < s.c + t.c → s.b + t.b ≤ 1 →
      Dom w ⟨min s.a t.a, s.b + t.b, s.c + t.c - 1⟩ := by
  intro s hs t ht h1 h2
  exact dom_swp (hD (swp s) (swp_That hs) (swp t) (swp_That ht) h1 h2)

theorem M_comm (s t : Pt) :
    (Pt.mk (min s.a t.a) (s.b + t.b - 1) (s.c + t.c)).le ⟨min t.a s.a, t.b + s.b - 1, t.c + s.c⟩ := by
  simp only [Pt.le]; refine ⟨(min_comm _ _).le, by linarith, by linarith⟩

theorem D3_deg {w : List ℝ} {t : Pt} (Y : Role) (ht : t ∈ That w) (htu : Unit t)
    (h1 : 1 < (eR Y).b + t.b) (h2 : (eR Y).c + t.c ≤ 1) :
    Dom w ⟨min (eR Y).a t.a, (eR Y).b + t.b - 1, (eR Y).c + t.c⟩ := by
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := htu
  cases Y <;> simp only [eR, eA, eB, eC] at h1 h2 ⊢
  · exact domA (min_le_left _ _) (by simp; linarith) (by simp; linarith)
  · exfalso; linarith
  · exact ⟨t, ht, min_le_right _ _, by simp, by simp⟩

theorem D3_BB {v : ℝ} {w : List ℝ} {s t : Pt} (hv0 : 0 < v) (hv : v ≤ 1 / 2) (ih : D3 w)
    (hs : s ∈ That w) (ht : t ∈ That w) (hsu : Unit s) (htu : Unit t)
    (hsbc : s.b + s.c ≤ 1 ∨ s.a = 0) (htbc : t.b + t.c ≤ 1 ∨ t.a = 0)
    (h1 : 1 < (tau .B v s).b + (tau .B v t).b) (h2 : (tau .B v s).c + (tau .B v t).c ≤ 1) :
    Dom (v :: w) ⟨min (tau .B v s).a (tau .B v t).a, (tau .B v s).b + (tau .B v t).b - 1,
      (tau .B v s).c + (tau .B v t).c⟩ := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hsu
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := htu
  have e : 0 ≤ 1 - 2 * v := by linarith
  simp only [tau, AND, OR] at h1 h2 ⊢
  rw [← mul_min_of_nonneg _ _ hv0.le]
  by_cases hb : 1 < s.b + t.b
  · by_cases hc : s.c + t.c ≤ 1
    · refine Dom.mono ?_ (dom_tau hv0.le (by linarith) .B (ih s hs t ht hb hc))
      simp only [Pt.le, tau, AND, OR]
      refine ⟨le_rfl, by linarith, by linarith⟩
    · push Not at hc
      have hm1 := min_le_left s.a t.a; have hm2 := min_le_right s.a t.a
      rcases hsbc with hsbc | hsa
      · rcases htbc with htbc | hta
        · exfalso; linarith
        · have hm : min s.a t.a ≤ 0 := hm2.trans hta.le
          exact domA (by simp only; nlinarith) (by simp only; nlinarith) (by simp only; linarith)
      · have hm : min s.a t.a ≤ 0 := hm1.trans hsa.le
        exact domA (by simp only; nlinarith) (by simp only; nlinarith) (by simp only; linarith)
  · push Not at hb
    by_cases hc : s.c + t.c ≤ 1
    · have hm1 := min_le_left s.a t.a
      exact dom_sig ⟨by simp only [sig]; nlinarith, by simp only [sig]; nlinarith,
        by simp only [sig]; nlinarith⟩
    · push Not at hc
      refine Dom.mono ?_ (dom_tau hv0.le (by linarith) .C (D3_mirror ih s hs t ht hc hb))
      simp only [Pt.le, tau, AND, OR]
      refine ⟨le_rfl, by nlinarith, by nlinarith⟩

theorem D3_BA {v : ℝ} {w : List ℝ} {s t : Pt} (hv0 : 0 < v) (hv : v ≤ 1 / 2)
    (hs : s ∈ That w) (hsu : Unit s) (htu : Unit t) :
    Dom (v :: w) ⟨min (tau .B v s).a (tau .A v t).a, (tau .B v s).b + (tau .A v t).b - 1,
      (tau .B v s).c + (tau .A v t).c⟩ := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hsu
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := htu
  have e : 0 ≤ 1 - 2 * v := by linarith
  refine Dom.mono ?_ (dom_tau hv0.le (by linarith) .C (dom_of_mem hs))
  simp only [Pt.le, tau, AND, OR]
  refine ⟨min_le_left _ _, ?_, ?_⟩
  · nlinarith [mul_nonneg e (by linarith : (0:ℝ) ≤ 1 - s.b), mul_nonneg hv0.le (by linarith : (0:ℝ) ≤ 1 - t.b)]
  · nlinarith [mul_nonneg e s5, mul_nonneg hv0.le (by linarith : (0:ℝ) ≤ 1 - t.c)]

theorem D3_BC {v : ℝ} {w : List ℝ} {s t : Pt} (hv0 : 0 < v) (hv : v ≤ 1 / 2) (ih : D3 w)
    (hs : s ∈ That w) (ht : t ∈ That w) (hsu : Unit s) (htu : Unit t)
    (hsbc : s.b + s.c ≤ 1 ∨ s.a = 0) (htbc : t.b + t.c ≤ 1 ∨ t.a = 0)
    (h1 : 1 < (tau .B v s).b + (tau .C v t).b) (h2 : (tau .B v s).c + (tau .C v t).c ≤ 1) :
    Dom (v :: w) ⟨min (tau .B v s).a (tau .C v t).a, (tau .B v s).b + (tau .C v t).b - 1,
      (tau .B v s).c + (tau .C v t).c⟩ := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hsu
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := htu
  have e : 0 ≤ 1 - 2 * v := by linarith
  simp only [tau, AND, OR] at h1 h2 ⊢
  rw [← mul_min_of_nonneg _ _ hv0.le]
  by_cases hb : 1 < s.b + t.b
  · by_cases hc : s.c + t.c ≤ 1
    · refine Dom.mono ?_ (dom_tau hv0.le (by linarith) .C (ih s hs t ht hb hc))
      simp only [Pt.le, tau, AND, OR]
      refine ⟨le_rfl, by nlinarith [mul_nonneg e (by linarith : (0:ℝ) ≤ 1 - s.b)],
        by nlinarith [mul_nonneg e s5]⟩
    · push Not at hc
      have hm1 := min_le_left s.a t.a; have hm2 := min_le_right s.a t.a
      rcases hsbc with hsbc | hsa
      · rcases htbc with htbc | hta
        · exfalso; linarith
        · have hm : min s.a t.a ≤ 0 := hm2.trans hta.le
          exact domA (by simp only; nlinarith) (by simp only; nlinarith) (by simp only; linarith)
      · have hm : min s.a t.a ≤ 0 := hm1.trans hsa.le
        exact domA (by simp only; nlinarith) (by simp only; nlinarith) (by simp only; linarith)
  · exfalso; push Not at hb
    nlinarith [mul_nonneg e (by linarith : (0:ℝ) ≤ 1 - s.b),
      mul_nonneg hv0.le (by linarith : (0:ℝ) ≤ 1 - s.b - t.b)]

/-- **Paper Lemma D3 (three-set drop-subadditivity; STEP9).** For weights in `(0, 1/2]` (any order),
if `s, t ∈ T^(w)` with `s_b + t_b > 1 ≥ s_c + t_c`, then some point of `T^(w)` dominates
`(min(s_a, t_a), s_b + t_b - 1, s_c + t_c)`. -/
theorem D3_holds : ∀ {w : List ℝ}, (∀ x ∈ w, 0 < x ∧ x ≤ 1 / 2) → D3 w
  | [], _ => by
    intro s hs t ht h1 h2
    rcases mem_That.1 hs with hsT | ⟨Y, rfl⟩
    · simp [T] at hsT
    · exact D3_deg Y ht (That_unit (by simp [OpenW]) ht) h1 h2
  | v :: w, hw => by
    have hv := hw v (by simp)
    have hw' : ∀ x ∈ w, 0 < x ∧ x ≤ 1 / 2 := fun x hx => hw x (by simp [hx])
    have hwo : OpenW (v :: w) := fun x hx => ⟨(hw x hx).1, by linarith [(hw x hx).2]⟩
    have hwo' : OpenW w := fun x hx => ⟨(hw' x hx).1, by linarith [(hw' x hx).2]⟩
    have ih := D3_holds hw'
    intro s hs t ht h1 h2
    rcases mem_That.1 hs with hsT | ⟨Y, rfl⟩
    swap
    · exact D3_deg Y ht (That_unit hwo ht) h1 h2
    rcases mem_That.1 ht with htT | ⟨Y, rfl⟩
    swap
    · exact Dom.mono (M_comm _ _) (D3_deg Y hs (That_unit hwo hs) (by linarith) (by linarith))
    obtain ⟨X, s', hs', rfl⟩ := T_cons_tau hsT
    obtain ⟨Z, t', ht', rfl⟩ := T_cons_tau htT
    have hsu := That_unit hwo' hs'
    have htu := That_unit hwo' ht'
    have hsbc := That_bc hw' hs'
    have htbc := That_bc hw' ht'
    have e1 := hsu.2.2.2.1; have e2 := htu.2.2.2.1
    have hv0 := hv.1
    cases X <;> cases Z
    · exfalso; simp only [tau, AND] at h1; nlinarith
    · exact Dom.mono (M_comm _ _) (D3_BA hv.1 hv.2 ht' htu hsu)
    · exfalso; simp only [tau, AND] at h1; nlinarith
    · exact D3_BA hv.1 hv.2 hs' hsu htu
    · exact D3_BB hv.1 hv.2 ih hs' ht' hsu htu hsbc htbc h1 h2
    · exact D3_BC hv.1 hv.2 ih hs' ht' hsu htu hsbc htbc h1 h2
    · exfalso; simp only [tau, AND] at h1; nlinarith
    · exact Dom.mono (M_comm _ _) (D3_BC hv.1 hv.2 ih ht' hs' htu hsu htbc hsbc (by linarith) (by linarith))
    · exfalso; simp only [tau, AND] at h1; nlinarith

/-! ### Three-point configurations -/

/-- Standing hypotheses of the TP3 induction step `TP3(u; v, w'')`: `0 < v < 1`, `v ≤ u ≤ 1`,
weights of `w''` in `(0,1)`. -/
structure Hyp (u v : ℝ) (w : List ℝ) : Prop where
  hv0 : 0 < v
  hv1 : v < 1
  hvu : v ≤ u
  hu1 : u ≤ 1
  hw : OpenW w

section Hyp
variable {u v : ℝ} {w : List ℝ}

theorem Hyp.u0 (H : Hyp u v w) : 0 ≤ u := H.hv0.le.trans H.hvu
theorem Hyp.v0 (H : Hyp u v w) : 0 ≤ v := H.hv0.le
theorem Hyp.v1 (H : Hyp u v w) : v ≤ 1 := H.hv1.le
theorem Hyp.unit (H : Hyp u v w) {s : Pt} (h : s ∈ That w) : Unit s := That_unit H.hw h
theorem Hyp.lift (H : Hyp u v w) {p : Pt} (X : Role) (h : Dom (u :: w) p) :
    Dom (u :: v :: w) (tau X v p) := dom_lift H.v0 H.hvu H.hu1 H.hw X h
theorem Hyp.tt (H : Hyp u v w) {s : Pt} (h : s ∈ That w) (X Y : Role) :
    Dom (u :: v :: w) (tau X u (tau Y v s)) :=
  dom_tau H.u0 H.hu1 X (dom_tau H.v0 H.v1 Y (dom_of_mem h))

end Hyp

theorem comb01 {u x y : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    0 ≤ u * x + (1 - u) * y ∧ u * x + (1 - u) * y ≤ 1 := by
  obtain ⟨hx0, hx1⟩ := hx; obtain ⟨hy0, hy1⟩ := hy
  constructor <;> nlinarith [mul_nonneg hu0 hx0, mul_nonneg (by linarith : (0:ℝ) ≤ 1 - u) hy0,
    mul_nonneg hu0 (by linarith : (0:ℝ) ≤ 1 - x), mul_nonneg (by linarith : (0:ℝ) ≤ 1 - u) (by linarith : (0:ℝ) ≤ 1 - y)]

theorem min_unit {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) : 0 ≤ min x y ∧ min x y ≤ 1 :=
  ⟨le_min hx.1 hy.1, (min_le_left _ _).trans hx.2⟩

theorem g_unit {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {t1 t2 t3 : Pt} (h1 : Unit t1) (h2 : Unit t2)
    (h3 : Unit t3) : Unit (g u t1 t2 t3) := by
  obtain ⟨a1, a1', b1, b1', c1, c1'⟩ := h1
  obtain ⟨a2, a2', b2, b2', c2, c2'⟩ := h2
  obtain ⟨a3, a3', b3, b3', c3, c3'⟩ := h3
  have ma := comb01 hu0 hu1 (min_unit ⟨a2, a2'⟩ ⟨a3, a3'⟩)
    (min_unit ⟨a1, a1'⟩ (min_unit ⟨a2, a2'⟩ ⟨a3, a3'⟩))
  have mb := comb01 hu0 hu1 (min_unit ⟨b1, b1'⟩ ⟨b3, b3'⟩)
    (min_unit ⟨b1, b1'⟩ (min_unit ⟨b2, b2'⟩ ⟨b3, b3'⟩))
  have mc := comb01 hu0 hu1 (min_unit ⟨c1, c1'⟩ ⟨c2, c2'⟩)
    (min_unit ⟨c1, c1'⟩ (min_unit ⟨c2, c2'⟩ ⟨c3, c3'⟩))
  exact ⟨ma.1, ma.2, mb.1, mb.2, mc.1, mc.2⟩

theorem g_eA {u : ℝ} {t2 t3 : Pt} (h2 : Unit t2) (h3 : Unit t3) :
    g u eA t2 t3 = ⟨u * min t2.a t3.a, u * t3.b + (1 - u) * min t2.b t3.b,
      u * t2.c + (1 - u) * min t2.c t3.c⟩ := by
  obtain ⟨a2, a2', b2, b2', c2, c2'⟩ := h2
  obtain ⟨a3, a3', b3, b3', c3, c3'⟩ := h3
  simp only [g, eA, Pt.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [min_eq_left (le_min a2 a3)]; ring
  · rw [min_eq_right b3', min_eq_right ((min_le_left _ _).trans b2')]
  · rw [min_eq_right c2', min_eq_right ((min_le_left _ _).trans c2')]

theorem g_b_aux (t1 t2 t3 : Pt) : min t1.b (min t2.b t3.b) ≤ min t1.b t3.b :=
  le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_right _ _))
theorem g_c_aux (t1 t2 t3 : Pt) : min t1.c (min t2.c t3.c) ≤ min t1.c t2.c :=
  le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))

/-- **Case Z (STEP6).** A zero coordinate of `g` (here: a nonpositive min) gives domination by a
degenerate point. -/
theorem dom_zero {W : List ℝ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {t1 t2 t3 : Pt} (h1 : Unit t1)
    (h2 : Unit t2) (h3 : Unit t3)
    (h : min t2.a t3.a ≤ 0 ∨ min t1.b t3.b ≤ 0 ∨ min t1.c t2.c ≤ 0) : Dom W (g u t1 t2 t3) := by
  have U := g_unit hu0 hu1 h1 h2 h3
  have hq : 0 ≤ 1 - u := by linarith
  rcases h with h | h | h
  · have h' : min t1.a (min t2.a t3.a) ≤ 0 := (min_le_right _ _).trans h
    refine ⟨eA, eR_mem W .A, ?_, U.2.2.2.1, U.2.2.2.2.2⟩
    simp only [g, eA]
    nlinarith [mul_le_mul_of_nonneg_left h hu0, mul_le_mul_of_nonneg_left h' hq]
  · have h' := (g_b_aux t1 t2 t3).trans h
    refine ⟨eB, eR_mem W .B, U.2.1, ?_, U.2.2.2.2.2⟩
    simp only [g, eB]
    nlinarith [mul_le_mul_of_nonneg_left h hu0, mul_le_mul_of_nonneg_left h' hq]
  · have h' := (g_c_aux t1 t2 t3).trans h
    refine ⟨eC, eR_mem W .C, U.2.1, U.2.2.2.1, ?_⟩
    simp only [g, eC]
    nlinarith [mul_le_mul_of_nonneg_left h hu0, mul_le_mul_of_nonneg_left h' hq]

/-- **Cases L, L1 (STEP6).** If the three relevant mins are `≤ v` then `g ≤ σ_v`. -/
theorem g_le_sig {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {t1 t2 t3 : Pt} (ha : min t2.a t3.a ≤ v)
    (hb : min t1.b t3.b ≤ v) (hc : min t1.c t2.c ≤ v) : (g u t1 t2 t3).le (sig v) := by
  have ha' : min t1.a (min t2.a t3.a) ≤ v := (min_le_right _ _).trans ha
  have hb' := (g_b_aux t1 t2 t3).trans hb
  have hc' := (g_c_aux t1 t2 t3).trans hc
  have hq : 0 ≤ 1 - u := by linarith
  simp only [Pt.le, g, sig]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left ha hu0, mul_le_mul_of_nonneg_left ha' hq]
  · nlinarith [mul_le_mul_of_nonneg_left hb hu0, mul_le_mul_of_nonneg_left hb' hq]
  · nlinarith [mul_le_mul_of_nonneg_left hc hu0, mul_le_mul_of_nonneg_left hc' hq]

theorem tau_a_le {v : ℝ} (hv0 : 0 ≤ v) {X : Role} (hX : X ≠ .A) {s : Pt} (hs : s.a ≤ 1) :
    (tau X v s).a ≤ v := by
  cases X <;> first | exact absurd rfl hX | (simp only [tau, AND]; nlinarith)
theorem tau_b_le {v : ℝ} (hv0 : 0 ≤ v) {X : Role} (hX : X ≠ .B) {s : Pt} (hs : s.b ≤ 1) :
    (tau X v s).b ≤ v := by
  cases X <;> first | exact absurd rfl hX | (simp only [tau, AND]; nlinarith)
theorem tau_c_le {v : ℝ} (hv0 : 0 ≤ v) {X : Role} (hX : X ≠ .C) {s : Pt} (hs : s.c ≤ 1) :
    (tau X v s).c ≤ v := by
  cases X <;> first | exact absurd rfl hX | (simp only [tau, AND]; nlinarith)

/-- **Case D2 (STEP6).** -/
theorem d2_C {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {t : Pt} (ht : Unit t) :
    (g u eA eB t).le (tau .C u t) := by
  obtain ⟨a, a', b, b', c, c'⟩ := ht
  simp (disch := first | assumption | norm_num) only [Pt.le, g, eA, eB, tau, AND, OR, min_eq_left,
    min_eq_right, min_self]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith
theorem d2_B {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {t : Pt} (ht : Unit t) :
    (g u eA t eC).le (tau .B u t) := by
  obtain ⟨a, a', b, b', c, c'⟩ := ht
  simp (disch := first | assumption | norm_num) only [Pt.le, g, eA, eC, tau, AND, OR, min_eq_left,
    min_eq_right, min_self]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith
theorem d2_A {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {t : Pt} (ht : Unit t) :
    (g u t eB eC).le (tau .A u t) := by
  obtain ⟨a, a', b, b', c, c'⟩ := ht
  simp (disch := first | assumption | norm_num) only [Pt.le, g, eB, eC, tau, AND, OR, min_eq_left,
    min_eq_right, min_self]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith
theorem d3_sig {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : (g u eA eB eC).le (sig u) := by
  simp only [Pt.le, g, eA, eB, eC, sig]; norm_num

/-- **Case D1-same (STEP6).** -/
theorem D1same_ineq {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (X : Role)
    {s2 s3 : Pt} (h2 : Unit s2) (h3 : Unit s3) :
    (g u eA (tau X v s2) (tau X v s3)).le (tau X v (g u eA s2 s3)) := by
  rw [g_eA (tau_unit hv0 hv1 X h2) (tau_unit hv0 hv1 X h3), g_eA h2 h3]
  have := mul_le_mul_of_nonneg_right hu1 hv0
  cases X <;> simp only [Pt.le, tau, ← AND_min hv0, ← OR_min hv1] <;> simp only [AND, OR] <;>
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- **Lemma R2 (observer, STEP10 (a)).** If `t1_a ≤ v` then
`g_u(t1, τ_A^v s2, τ_A^v s3) ≤ τ_A^v(g_u(e_A, s2, s3))`. -/
theorem R2_ineq {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) {t1 s2 s3 : Pt}
    (h1a : t1.a ≤ v) (h2 : Unit s2) (h3 : Unit s3) :
    (g u t1 (tau .A v s2) (tau .A v s3)).le (tau .A v (g u eA s2 s3)) := by
  rw [g_eA h2 h3]
  have hq : 0 ≤ 1 - u := by linarith
  simp only [Pt.le, g, tau, ← OR_min hv1, ← AND_min hv0]
  have f1 := (min_le_left t1.a (OR v (min s2.a s3.a))).trans h1a
  have f2 := min_le_right t1.b (AND v s3.b)
  have f3 := min_le_right t1.b (AND v (min s2.b s3.b))
  have f4 := min_le_right t1.c (AND v s2.c)
  have f5 := min_le_right t1.c (AND v (min s2.c s3.c))
  have k := mul_le_mul_of_nonneg_right hu1 hv0
  simp only [AND, OR] at f1 f2 f3 f4 f5 ⊢
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left f1 hq]
  · nlinarith [mul_le_mul_of_nonneg_left f2 hu0, mul_le_mul_of_nonneg_left f3 hq]
  · nlinarith [mul_le_mul_of_nonneg_left f4 hu0, mul_le_mul_of_nonneg_left f5 hq]

section Core
variable {u v : ℝ} {w : List ℝ}

theorem c1_same (H : Hyp u v w) (IH : TP3 u w) (X : Role) {s2 s3 : Pt} (hs2 : s2 ∈ That w)
    (hs3 : s3 ∈ That w) : Dom (u :: v :: w) (g u eA (tau X v s2) (tau X v s3)) :=
  Dom.mono (D1same_ineq H.u0 H.hu1 H.v0 H.v1 X (H.unit hs2) (H.unit hs3))
    (H.lift X (IH eA (eR_mem w .A) s2 hs2 s3 hs3))

theorem c1_low (H : Hyp u v w) (X2 X3 : Role) (ha : X2 ≠ .A ∨ X3 ≠ .A) (hb : X3 ≠ .B)
    (hc : X2 ≠ .C) {s2 s3 : Pt} (hs2 : s2 ∈ That w) (hs3 : s3 ∈ That w) :
    Dom (u :: v :: w) (g u eA (tau X2 v s2) (tau X3 v s3)) := by
  have U2 := H.unit hs2; have U3 := H.unit hs3
  refine dom_sig (Pt.le_trans (g_le_sig H.u0 H.hu1 ?_ ?_ ?_) ⟨H.hvu, H.hvu, H.hvu⟩)
  · rcases ha with ha | ha
    · exact (min_le_left _ _).trans (tau_a_le H.v0 ha U2.2.1)
    · exact (min_le_right _ _).trans (tau_a_le H.v0 ha U3.2.1)
  · exact (min_le_right _ _).trans (tau_b_le H.v0 hb U3.2.2.2.1)
  · exact (min_le_right _ _).trans (tau_c_le H.v0 hc U2.2.2.2.2.2)

/-- **Lemma R1, pattern (A,B) (STEP9).** -/
theorem c1_AB (H : Hyp u v w) {s2 s3 : Pt} (hs2 : s2 ∈ That w) (hs3 : s3 ∈ That w) :
    Dom (u :: v :: w) (g u eA (tau .A v s2) (tau .B v s3)) := by
  obtain ⟨a2, a2', b2, b2', c2, c2'⟩ := H.unit hs2
  obtain ⟨a3, a3', b3, b3', c3, c3'⟩ := H.unit hs3
  have hu0 := H.u0; have hv0 := H.v0; have hvu := H.hvu
  have hq : 0 ≤ 1 - u := by linarith [H.hu1]
  refine Dom.mono ?_ (H.tt hs3 .B .C)
  rw [g_eA (tau_unit H.v0 H.v1 _ (H.unit hs2)) (tau_unit H.v0 H.v1 _ (H.unit hs3))]
  simp only [Pt.le, tau]
  have f1 := min_le_right (OR v s2.a) (AND v s3.a)
  have f2 := min_le_left (AND v s2.b) (OR v s3.b)
  have f3 := min_le_right (AND v s2.c) (AND v s3.c)
  simp only [AND, OR] at f1 f2 f3 ⊢
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left f1 hu0]
  · nlinarith [mul_le_mul_of_nonneg_left f2 hq, mul_nonneg (by linarith : (0:ℝ) ≤ u - v)
      (by linarith : (0:ℝ) ≤ 1 - s3.b), mul_nonneg (mul_nonneg hq hv0) (by linarith : (0:ℝ) ≤ 1 - s2.b)]
  · nlinarith [mul_le_mul_of_nonneg_left f3 hq, mul_nonneg (by linarith : (0:ℝ) ≤ u - v) c3,
      mul_nonneg (mul_nonneg hu0 hv0) (by linarith : (0:ℝ) ≤ 1 - s2.c)]

/-- **Lemma R1, pattern (C,A) (STEP9).** -/
theorem c1_CA (H : Hyp u v w) {s2 s3 : Pt} (hs2 : s2 ∈ That w) (hs3 : s3 ∈ That w) :
    Dom (u :: v :: w) (g u eA (tau .C v s2) (tau .A v s3)) := by
  obtain ⟨a2, a2', b2, b2', c2, c2'⟩ := H.unit hs2
  obtain ⟨a3, a3', b3, b3', c3, c3'⟩ := H.unit hs3
  have hu0 := H.u0; have hv0 := H.v0; have hvu := H.hvu
  have hq : 0 ≤ 1 - u := by linarith [H.hu1]
  refine Dom.mono ?_ (H.tt hs2 .C .B)
  rw [g_eA (tau_unit H.v0 H.v1 _ (H.unit hs2)) (tau_unit H.v0 H.v1 _ (H.unit hs3))]
  simp only [Pt.le, tau]
  have f1 := min_le_left (AND v s2.a) (OR v s3.a)
  have f2 := min_le_left (AND v s2.b) (AND v s3.b)
  have f3 := min_le_right (OR v s2.c) (AND v s3.c)
  simp only [AND, OR] at f1 f2 f3 ⊢
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left f1 hu0]
  · nlinarith [mul_le_mul_of_nonneg_left f2 hq, mul_nonneg (by linarith : (0:ℝ) ≤ u - v) b2,
      mul_nonneg (mul_nonneg hu0 hv0) (by linarith : (0:ℝ) ≤ 1 - s3.b)]
  · nlinarith [mul_le_mul_of_nonneg_left f3 hq, mul_nonneg (by linarith : (0:ℝ) ≤ u - v)
      (by linarith : (0:ℝ) ≤ 1 - s2.c), mul_nonneg (mul_nonneg hq hv0) (by linarith : (0:ℝ) ≤ 1 - s3.c)]

/-- **Lemma R1, pattern (C,B), case (ii) (STEP9; uses Lemma D3 at level `w''`).** -/
theorem c1_CB_ii (H : Hyp u v w) (hD : D3 w) {s2 s3 : Pt} (hs2 : s2 ∈ That w) (hs3 : s3 ∈ That w)
    (hb : 1 < s2.b + s3.b) (hc : s2.c + s3.c ≤ 1) :
    Dom (u :: v :: w) (g u eA (tau .C v s2) (tau .B v s3)) := by
  obtain ⟨a2, a2', b2, b2', c2, c2'⟩ := H.unit hs2
  obtain ⟨a3, a3', b3, b3', c3, c3'⟩ := H.unit hs3
  have hu0 := H.u0; have hv0 := H.v0; have hvu := H.hvu
  have hq : 0 ≤ 1 - u := by linarith [H.hu1]
  refine Dom.mono ?_ (dom_tau H.u0 H.hu1 .B (dom_tau H.v0 H.v1 .C (hD s2 hs2 s3 hs3 hb hc)))
  rw [g_eA (tau_unit H.v0 H.v1 _ (H.unit hs2)) (tau_unit H.v0 H.v1 _ (H.unit hs3))]
  simp only [Pt.le, tau, ← AND_min hv0]
  have f2 := min_le_left (AND v s2.b) (OR v s3.b)
  have f3 := min_le_right (OR v s2.c) (AND v s3.c)
  simp only [AND, OR] at f2 f3 ⊢
  refine ⟨le_rfl, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left f2 hq, mul_nonneg (by linarith : (0:ℝ) ≤ u - v)
      (by linarith : (0:ℝ) ≤ 1 - s3.b)]
  · nlinarith [mul_le_mul_of_nonneg_left f3 hq, mul_nonneg (by linarith : (0:ℝ) ≤ u - v) c3]

/-- **Lemma R1, pattern (C,B) (STEP9).** -/
theorem c1_CB (H : Hyp u v w) (hD : D3 w) (hbc : ∀ p ∈ That w, p.b + p.c ≤ 1 ∨ p.a = 0)
    {s2 s3 : Pt} (hs2 : s2 ∈ That w) (hs3 : s3 ∈ That w) :
    Dom (u :: v :: w) (g u eA (tau .C v s2) (tau .B v s3)) := by
  have U2 := H.unit hs2; have U3 := H.unit hs3
  obtain ⟨a2, a2', b2, b2', c2, c2'⟩ := U2
  obtain ⟨a3, a3', b3, b3', c3, c3'⟩ := U3
  have hu0 := H.u0; have hv0 := H.v0; have hvu := H.hvu
  have hq : 0 ≤ 1 - u := by linarith [H.hu1]
  have hv1 : 0 ≤ 1 - v := by linarith [H.hv1]
  by_cases hb : 1 < s2.b + s3.b
  · by_cases hc : s2.c + s3.c ≤ 1
    · exact c1_CB_ii H hD hs2 hs3 hb hc
    · push Not at hc
      have Z : min (tau .C v s2).a (tau .B v s3).a ≤ 0 → Dom (u :: v :: w) (g u eA (tau .C v s2) (tau .B v s3)) :=
        fun h => dom_zero H.u0 H.hu1 (eR_unit .A) (tau_unit H.v0 H.v1 _ (H.unit hs2))
          (tau_unit H.v0 H.v1 _ (H.unit hs3)) (Or.inl h)
      rcases hbc s2 hs2 with h2 | h2
      · rcases hbc s3 hs3 with h3 | h3
        · exfalso; linarith
        · exact Z ((min_le_right _ _).trans (by simp only [tau, AND]; rw [h3]; simp))
      · exact Z ((min_le_left _ _).trans (by simp only [tau, AND]; rw [h2]; simp))
  · push Not at hb
    by_cases hc : 1 < s2.c + s3.c
    · have := c1_CB_ii H hD (swp_That hs3) (swp_That hs2) (by simp only [swp]; linarith)
        (by simp only [swp]; linarith)
      have e : g u eA (tau .C v (swp s3)) (tau .B v (swp s2)) =
          swp (g u eA (tau .C v s2) (tau .B v s3)) := g_swp u eA (tau .C v s2) (tau .B v s3)
      rw [e] at this
      exact dom_swp this
    · push Not at hc
      refine dom_sig ?_
      rw [g_eA (tau_unit H.v0 H.v1 _ (H.unit hs2)) (tau_unit H.v0 H.v1 _ (H.unit hs3))]
      simp only [Pt.le, tau, sig]
      have f1 := min_le_left (AND v s2.a) (AND v s3.a)
      have f2 := min_le_left (AND v s2.b) (OR v s3.b)
      have f3 := min_le_right (OR v s2.c) (AND v s3.c)
      simp only [AND, OR] at f1 f2 f3 ⊢
      refine ⟨?_, ?_, ?_⟩
      · nlinarith [mul_le_mul_of_nonneg_left f1 hu0, mul_le_mul_of_nonneg_right a2' hv0,
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a2' hv0) hu0, H.hv1]
      · nlinarith [mul_le_mul_of_nonneg_left f2 hq, mul_nonneg (by linarith : (0:ℝ) ≤ u - v) b2,
          mul_nonneg (mul_nonneg hu0 hv1) (by linarith : (0:ℝ) ≤ 1 - s2.b - s3.b)]
      · nlinarith [mul_le_mul_of_nonneg_left f3 hq, mul_nonneg (by linarith : (0:ℝ) ≤ u - v) c3,
          mul_nonneg (mul_nonneg hu0 hv1) (by linarith : (0:ℝ) ≤ 1 - s2.c - s3.c)]

/-- TP3 configurations with exactly one degenerate argument, normalised to `t1 = e_A`. -/
theorem core1 (H : Hyp u v w) (hD : D3 w) (hbc : ∀ p ∈ That w, p.b + p.c ≤ 1 ∨ p.a = 0)
    (IH : TP3 u w) (X2 X3 : Role) {s2 s3 : Pt} (hs2 : s2 ∈ That w) (hs3 : s3 ∈ That w) :
    Dom (u :: v :: w) (g u eA (tau X2 v s2) (tau X3 v s3)) := by
  cases X2 <;> cases X3
  · exact c1_same H IH .A hs2 hs3
  · exact c1_AB H hs2 hs3
  · exact c1_low H .A .C (Or.inr (by decide)) (by decide) (by decide) hs2 hs3
  · exact c1_low H .B .A (Or.inl (by decide)) (by decide) (by decide) hs2 hs3
  · exact c1_same H IH .B hs2 hs3
  · exact c1_low H .B .C (Or.inl (by decide)) (by decide) (by decide) hs2 hs3
  · exact c1_CA H hs2 hs3
  · exact c1_CB H hD hbc hs2 hs3
  · exact c1_same H IH .C hs2 hs3

theorem c0_same (H : Hyp u v w) (IH : TP3 u w) (X : Role) {s1 s2 s3 : Pt} (hs1 : s1 ∈ That w)
    (hs2 : s2 ∈ That w) (hs3 : s3 ∈ That w) :
    Dom (u :: v :: w) (g u (tau X v s1) (tau X v s2) (tau X v s3)) := by
  rw [lemmaC u H.v0 H.v1 X]
  exact H.lift X (IH s1 hs1 s2 hs2 s3 hs3)

theorem c0_PA (H : Hyp u v w) (IH : TP3 u w) (X1 : Role) (hX1 : X1 ≠ .A) {s1 s2 s3 : Pt}
    (hs1 : s1 ∈ That w) (hs2 : s2 ∈ That w) (hs3 : s3 ∈ That w) :
    Dom (u :: v :: w) (g u (tau X1 v s1) (tau .A v s2) (tau .A v s3)) :=
  Dom.mono (R2_ineq H.u0 H.hu1 H.v0 H.v1 (tau_a_le H.v0 hX1 (H.unit hs1).2.1) (H.unit hs2)
    (H.unit hs3)) (H.lift .A (IH eA (eR_mem w .A) s2 hs2 s3 hs3))

theorem c0_PB (H : Hyp u v w) (IH : TP3 u w) (X2 : Role) (hX2 : X2 ≠ .B) {s1 s2 s3 : Pt}
    (hs1 : s1 ∈ That w) (hs2 : s2 ∈ That w) (hs3 : s3 ∈ That w) :
    Dom (u :: v :: w) (g u (tau .B v s1) (tau X2 v s2) (tau .B v s3)) := by
  apply rot_cfg
  simp only [rot_tau]
  exact c0_PA H IH (rotR X2) (by cases X2 <;> first | exact absurd rfl hX2 | decide)
    (rot_That hs2) (rot_That hs3) (rot_That hs1)

theorem c0_PC (H : Hyp u v w) (IH : TP3 u w) (X3 : Role) (hX3 : X3 ≠ .C) {s1 s2 s3 : Pt}
    (hs1 : s1 ∈ That w) (hs2 : s2 ∈ That w) (hs3 : s3 ∈ That w) :
    Dom (u :: v :: w) (g u (tau .C v s1) (tau .C v s2) (tau X3 v s3)) := by
  apply rot_cfg; apply rot_cfg
  simp only [rot_tau]
  exact c0_PA H IH (rotR (rotR X3)) (by cases X3 <;> first | exact absurd rfl hX3 | decide)
    (rot_That (rot_That hs3)) (rot_That (rot_That hs1)) (rot_That (rot_That hs2))

theorem c0_low (H : Hyp u v w) (X1 X2 X3 : Role) (ha : X2 ≠ .A ∨ X3 ≠ .A) (hb : X1 ≠ .B ∨ X3 ≠ .B)
    (hc : X1 ≠ .C ∨ X2 ≠ .C) {s1 s2 s3 : Pt} (hs1 : s1 ∈ That w) (hs2 : s2 ∈ That w)
    (hs3 : s3 ∈ That w) : Dom (u :: v :: w) (g u (tau X1 v s1) (tau X2 v s2) (tau X3 v s3)) := by
  have U1 := H.unit hs1; have U2 := H.unit hs2; have U3 := H.unit hs3
  refine dom_sig (Pt.le_trans (g_le_sig H.u0 H.hu1 ?_ ?_ ?_) ⟨H.hvu, H.hvu, H.hvu⟩)
  · rcases ha with ha | ha
    · exact (min_le_left _ _).trans (tau_a_le H.v0 ha U2.2.1)
    · exact (min_le_right _ _).trans (tau_a_le H.v0 ha U3.2.1)
  · rcases hb with hb | hb
    · exact (min_le_left _ _).trans (tau_b_le H.v0 hb U1.2.2.2.1)
    · exact (min_le_right _ _).trans (tau_b_le H.v0 hb U3.2.2.2.1)
  · rcases hc with hc | hc
    · exact (min_le_left _ _).trans (tau_c_le H.v0 hc U1.2.2.2.2.2)
    · exact (min_le_right _ _).trans (tau_c_le H.v0 hc U2.2.2.2.2.2)

/-- TP3 configurations with no degenerate argument (cases S, R2 and its rotations, L). -/
theorem core0 (H : Hyp u v w) (IH : TP3 u w) (X1 X2 X3 : Role) {s1 s2 s3 : Pt} (hs1 : s1 ∈ That w)
    (hs2 : s2 ∈ That w) (hs3 : s3 ∈ That w) :
    Dom (u :: v :: w) (g u (tau X1 v s1) (tau X2 v s2) (tau X3 v s3)) := by
  cases X1 <;> cases X2 <;> cases X3
  · exact c0_same H IH .A hs1 hs2 hs3
  · exact c0_low H .A .A .B (by decide) (by decide) (by decide) hs1 hs2 hs3
  · exact c0_low H .A .A .C (by decide) (by decide) (by decide) hs1 hs2 hs3
  · exact c0_low H .A .B .A (by decide) (by decide) (by decide) hs1 hs2 hs3
  · exact c0_low H .A .B .B (by decide) (by decide) (by decide) hs1 hs2 hs3
  · exact c0_low H .A .B .C (by decide) (by decide) (by decide) hs1 hs2 hs3
  · exact c0_low H .A .C .A (by decide) (by decide) (by decide) hs1 hs2 hs3
  · exact c0_low H .A .C .B (by decide) (by decide) (by decide) hs1 hs2 hs3
  · exact c0_low H .A .C .C (by decide) (by decide) (by decide) hs1 hs2 hs3
  · exact c0_PA H IH .B (by decide) hs1 hs2 hs3
  · exact c0_PB H IH .A (by decide) hs1 hs2 hs3
  · exact c0_low H .B .A .C (by decide) (by decide) (by decide) hs1 hs2 hs3
  · exact c0_low H .B .B .A (by decide) (by decide) (by decide) hs1 hs2 hs3
  · exact c0_same H IH .B hs1 hs2 hs3
  · exact c0_low H .B .B .C (by decide) (by decide) (by decide) hs1 hs2 hs3
  · exact c0_low H .B .C .A (by decide) (by decide) (by decide) hs1 hs2 hs3
  · exact c0_PB H IH .C (by decide) hs1 hs2 hs3
  · exact c0_low H .B .C .C (by decide) (by decide) (by decide) hs1 hs2 hs3
  · exact c0_PA H IH .C (by decide) hs1 hs2 hs3
  · exact c0_low H .C .A .B (by decide) (by decide) (by decide) hs1 hs2 hs3
  · exact c0_low H .C .A .C (by decide) (by decide) (by decide) hs1 hs2 hs3
  · exact c0_low H .C .B .A (by decide) (by decide) (by decide) hs1 hs2 hs3
  · exact c0_low H .C .B .B (by decide) (by decide) (by decide) hs1 hs2 hs3
  · exact c0_low H .C .B .C (by decide) (by decide) (by decide) hs1 hs2 hs3
  · exact c0_PC H IH .A (by decide) hs1 hs2 hs3
  · exact c0_PC H IH .B (by decide) hs1 hs2 hs3
  · exact c0_same H IH .C hs1 hs2 hs3

set_option linter.unusedTactic false in
/-- The induction step of TP3 (STEP11 assembly): `TP3(u; w'')` implies `TP3(u; v, w'')`. -/
theorem TP3_step (H : Hyp u v w) (hD : D3 w) (hbc : ∀ p ∈ That w, p.b + p.c ≤ 1 ∨ p.a = 0)
    (IH : TP3 u w) : TP3 u (v :: w) := by
  have hwo : OpenW (v :: w) := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨H.hv0, H.hv1⟩
    · exact H.hw x hx
  intro t1 ht1 t2 ht2 t3 ht3
  have U1 := That_unit hwo ht1; have U2 := That_unit hwo ht2; have U3 := That_unit hwo ht3
  have Z := fun h => dom_zero (W := u :: v :: w) H.u0 H.hu1 U1 U2 U3 h
  show Dom (u :: v :: w) (g u t1 t2 t3)
  rcases mem_That.1 ht1 with h1 | ⟨Y1, rfl⟩ <;> rcases mem_That.1 ht2 with h2 | ⟨Y2, rfl⟩ <;>
    rcases mem_That.1 ht3 with h3 | ⟨Y3, rfl⟩
  · obtain ⟨X1, s1, hs1, rfl⟩ := T_cons_tau h1
    obtain ⟨X2, s2, hs2, rfl⟩ := T_cons_tau h2
    obtain ⟨X3, s3, hs3, rfl⟩ := T_cons_tau h3
    exact core0 H IH X1 X2 X3 hs1 hs2 hs3
  · cases Y3
    · exact Z (Or.inl (min_le_right _ _))
    · exact Z (Or.inr (Or.inl (min_le_right _ _)))
    · obtain ⟨X1, s1, hs1, rfl⟩ := T_cons_tau h1
      obtain ⟨X2, s2, hs2, rfl⟩ := T_cons_tau h2
      refine rot_cfg (rot_cfg ?_)
      simp only [rot_tau]
      exact core1 H hD hbc IH _ _ (rot_That (rot_That hs1)) (rot_That (rot_That hs2))
  · cases Y2
    · exact Z (Or.inl (min_le_left _ _))
    · obtain ⟨X1, s1, hs1, rfl⟩ := T_cons_tau h1
      obtain ⟨X3, s3, hs3, rfl⟩ := T_cons_tau h3
      refine rot_cfg ?_
      simp only [rot_tau]
      exact core1 H hD hbc IH _ _ (rot_That hs3) (rot_That hs1)
    · exact Z (Or.inr (Or.inr (min_le_right _ _)))
  · cases Y2 <;> cases Y3 <;>
    first
      | exact Z (Or.inl (min_le_left _ _)) | exact Z (Or.inl (min_le_right _ _))
      | exact Z (Or.inr (Or.inl (min_le_left _ _))) | exact Z (Or.inr (Or.inl (min_le_right _ _)))
      | exact Z (Or.inr (Or.inr (min_le_left _ _))) | exact Z (Or.inr (Or.inr (min_le_right _ _)))
      | exact Dom.mono (d2_A H.u0 H.hu1 U1) (dom_of_T (tau_T h1))
  · cases Y1
    · obtain ⟨X2, s2, hs2, rfl⟩ := T_cons_tau h2
      obtain ⟨X3, s3, hs3, rfl⟩ := T_cons_tau h3
      exact core1 H hD hbc IH X2 X3 hs2 hs3
    · exact Z (Or.inr (Or.inl (min_le_left _ _)))
    · exact Z (Or.inr (Or.inr (min_le_left _ _)))
  · cases Y1 <;> cases Y3 <;>
    first
      | exact Z (Or.inl (min_le_left _ _)) | exact Z (Or.inl (min_le_right _ _))
      | exact Z (Or.inr (Or.inl (min_le_left _ _))) | exact Z (Or.inr (Or.inl (min_le_right _ _)))
      | exact Z (Or.inr (Or.inr (min_le_left _ _))) | exact Z (Or.inr (Or.inr (min_le_right _ _)))
      | exact Dom.mono (d2_B H.u0 H.hu1 U2) (dom_of_T (tau_T h2))
  · cases Y1 <;> cases Y2 <;>
    first
      | exact Z (Or.inl (min_le_left _ _)) | exact Z (Or.inl (min_le_right _ _))
      | exact Z (Or.inr (Or.inl (min_le_left _ _))) | exact Z (Or.inr (Or.inl (min_le_right _ _)))
      | exact Z (Or.inr (Or.inr (min_le_left _ _))) | exact Z (Or.inr (Or.inr (min_le_right _ _)))
      | exact Dom.mono (d2_C H.u0 H.hu1 U3) (dom_of_T (tau_T h3))
  · cases Y1 <;> cases Y2 <;> cases Y3 <;>
    first
      | exact Z (Or.inl (min_le_left _ _)) | exact Z (Or.inl (min_le_right _ _))
      | exact Z (Or.inr (Or.inl (min_le_left _ _))) | exact Z (Or.inr (Or.inl (min_le_right _ _)))
      | exact Z (Or.inr (Or.inr (min_le_left _ _))) | exact Z (Or.inr (Or.inr (min_le_right _ _)))
      | exact dom_sig (d3_sig H.u0 H.hu1)

end Core

/-- **Paper TP3 (NOTE 3.2, STEP11).** For `0 < u < 1` and weights `w'` in `(0,1)` with every weight
of `w'` at most `u` and every weight of `w'` after the first at most `1/2`: for all
`t1, t2, t3 ∈ T^(w')`, `g_u(t1,t2,t3)` is dominated by a point of `T^(u, w')`. -/
theorem TP3_general {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    ∀ w : List ℝ, OpenW w → (∀ x ∈ w, x ≤ u) → (∀ x ∈ w.tail, x ≤ 1 / 2) → TP3 u w
  | [], _, _, _ => TP3_nil ⟨hu0.le, hu1.le⟩
  | v :: w, hw, hle, hhalf => by
    have hv := hw v (by simp)
    have hw' : OpenW w := fun x hx => hw x (by simp [hx])
    have hhalf' : ∀ x ∈ w, x ≤ 1 / 2 := by simpa using hhalf
    have hw2 : ∀ x ∈ w, 0 < x ∧ x ≤ 1 / 2 := fun x hx => ⟨(hw' x hx).1, hhalf' x hx⟩
    have IH := TP3_general hu0 hu1 w hw' (fun x hx => hle x (by simp [hx]))
      (fun x hx => hhalf' x (List.mem_of_mem_tail hx))
    exact TP3_step ⟨hv.1, hv.2, hle v (by simp), hu1.le, hw'⟩ (D3_holds hw2)
      (fun p hp => That_bc hw2 hp) IH

/-- **Paper Theorem T (triple-chain theorem, STEP11), domination half, for all `K`.** Let
`w = (w_1 ≥ w_2 ≥ … ≥ w_K)` with all `w_i ∈ (0,1)` and `w_3, w_4, … ≤ 1/2` (i.e. `w_3 ≤ 1/2`;
vacuous for `K ≤ 2`). Then every 3-wise cross-intersecting triple of up-sets on `[K]` has measure
vector `(μ_w F_A, μ_w F_B, μ_w F_C)` dominated by a point of `T^(w) = T(w) ∪ {e_A, e_B, e_C}`.
(Together with `T_attained` and `T_antichain`, the Pareto set of non-degenerate triples is `T(w)`.) -/
theorem theoremT (w : List ℝ) (hw : OpenW w) (hdec : w.Pairwise (· ≥ ·))
    (hhalf : ∀ x ∈ w.drop 2, x ≤ 1 / 2) : CL3 w := by
  refine CL3_of_TP3 w (fun x hx => ⟨(hw x hx).1.le, (hw x hx).2.le⟩) ?_
  intro l₁ l₂ u h
  subst h
  have hu : u ∈ l₁ ++ u :: l₂ := by simp
  refine TP3_general (hw u hu).1 (hw u hu).2 l₂ (fun x hx => hw x (by simp [hx])) ?_ ?_
  · intro x hx
    exact (List.pairwise_cons.1 (List.pairwise_append.1 hdec).2.1).1 x hx
  · intro x hx
    apply hhalf
    have hx' := List.mem_of_mem_tail hx
    rcases l₁ with _ | ⟨a, _ | ⟨b, l⟩⟩
    · rcases l₂ with _ | ⟨c, l₂⟩
      · simp at hx
      · simpa using hx
    · simpa using hx'
    · simp [hx']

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
#print axioms TripleChain.D3_holds
#print axioms TripleChain.R2_ineq
#print axioms TripleChain.TP3_general
#print axioms TripleChain.theoremT
