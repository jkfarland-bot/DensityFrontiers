import Mathlib

/-!
# The two-set frontier: finite combinatorial core (paper 2, Theorem A(i))

Weights `w_1 ≥ … ≥ w_K` in `(0,1/2]`, product measure `μ_w` on `Finset (Fin K)`, cross-intersecting
up-sets `F, G`. Main results:
* `domination`: `(μF, μG)` is dominated by a point of the prefix chain `Ch(w)` (hard direction);
* `attainment`: every point of `Ch(w)` is `(μF, μG)` for a cross-intersecting pair of up-sets;
* `section_reduction`, `mu_decomp`: the first-coordinate section reduction;
* `dropSub` (Lemma D) and `twoPoint` (Lemma TP) of STEP8;
* `Ch_235`, `chain235_antichain`, `frontier_235`, `attained_235`: the instance `w = (1/2,1/3,1/5)`.
Sources: v12_run/run12h_1221/lanes/L2/STEP1, STEP6, STEP8; lanesC/D2/NOTE.md sec. 1.
-/

open Finset

namespace DensityFrontiers.TwoSet

/-- `AND_u` acting on the first coordinate and `OR_u` on the second: `(x,y) ↦ (u x, u + (1-u) y)`. -/
def andMap {α : Type*} [Ring α] (u : α) (P : α × α) : α × α := (u * P.1, u + (1 - u) * P.2)

/-- `OR_u` on the first coordinate and `AND_u` on the second: `(x,y) ↦ (u + (1-u) x, u y)`. -/
def orMap {α : Type*} [Ring α] (u : α) (P : α × α) : α × α := (u + (1 - u) * P.1, u * P.2)

/-- The prefix chain `Ch(w)` (as a list, with repetitions):
`Ch() = {(0,1),(1,0)}`, `Ch(u,w') = (AND_u × OR_u)(Ch w') ∪ (OR_u × AND_u)(Ch w')`. -/
def Ch {α : Type*} [Ring α] : List α → List (α × α)
  | [] => [(0, 1), (1, 0)]
  | u :: w => (Ch w).map (andMap u) ++ (Ch w).map (orMap u)

lemma and_mem {u : ℝ} {w : List ℝ} {R : ℝ × ℝ} (h : R ∈ Ch w) : andMap u R ∈ Ch (u :: w) :=
  List.mem_append_left _ (List.mem_map_of_mem h)

lemma or_mem {u : ℝ} {w : List ℝ} {R : ℝ × ℝ} (h : R ∈ Ch w) : orMap u R ∈ Ch (u :: w) :=
  List.mem_append_right _ (List.mem_map_of_mem h)

lemma mem_Ch_cons {u : ℝ} {w : List ℝ} {P : ℝ × ℝ} :
    P ∈ Ch (u :: w) ↔ (∃ R ∈ Ch w, andMap u R = P) ∨ (∃ R ∈ Ch w, orMap u R = P) := by
  simp only [Ch, List.mem_append, List.mem_map]

lemma one_zero_mem (w : List ℝ) : ((1 : ℝ), (0 : ℝ)) ∈ Ch w := by
  induction w with
  | nil => simp [Ch]
  | cons u w ih =>
    have := or_mem (u := u) ih
    simpa [orMap] using this

lemma zero_one_mem (w : List ℝ) : ((0 : ℝ), (1 : ℝ)) ∈ Ch w := by
  induction w with
  | nil => simp [Ch]
  | cons u w ih =>
    have := and_mem (u := u) ih
    simpa [andMap] using this

/-- Fact F1: `Ch` is closed under swapping coordinates. -/
lemma Ch_swap {w : List ℝ} : ∀ P ∈ Ch w, P.swap ∈ Ch w := by
  induction w with
  | nil => intro P hP; simp [Ch] at hP ⊢; rcases hP with rfl | rfl <;> simp
  | cons u w ih =>
    intro P hP
    rcases mem_Ch_cons.1 hP with ⟨R, hR, rfl⟩ | ⟨R, hR, rfl⟩
    · have := or_mem (u := u) (ih R hR)
      simpa [andMap, orMap] using this
    · have := and_mem (u := u) (ih R hR)
      simpa [andMap, orMap] using this

/-- Fact F2 (with bounds): points of `Ch` have nonnegative coordinates with sum `≤ 1`. -/
lemma Ch_bounds {w : List ℝ} (hw : ∀ u ∈ w, 0 ≤ u ∧ u ≤ 1 / 2) :
    ∀ P ∈ Ch w, 0 ≤ P.1 ∧ 0 ≤ P.2 ∧ P.1 + P.2 ≤ 1 := by
  induction w with
  | nil => intro P hP; simp [Ch] at hP; rcases hP with rfl | rfl <;> norm_num
  | cons u w ih =>
    intro P hP
    have hu := hw u (by simp)
    have ih' := ih (fun v hv => hw v (by simp [hv]))
    rcases mem_Ch_cons.1 hP with ⟨R, hR, rfl⟩ | ⟨R, hR, rfl⟩ <;>
      obtain ⟨h1, h2, h3⟩ := ih' R hR <;> simp only [andMap, orMap] <;>
      refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- Statement of Lemma D (drop-subadditivity) for a weight list. -/
def DropSub (w : List ℝ) : Prop :=
  ∀ P ∈ Ch w, ∀ P' ∈ Ch w, P.1 + P'.1 ≤ 1 → ∃ Q ∈ Ch w, P.1 + P'.1 ≤ Q.1 ∧ P.2 + P'.2 - 1 ≤ Q.2

/-- Mirror form D* obtained from D by the swap symmetry. -/
lemma dropSub_mirror {w : List ℝ} (hD : DropSub w) :
    ∀ P ∈ Ch w, ∀ P' ∈ Ch w, P.2 + P'.2 ≤ 1 → ∃ Q ∈ Ch w, P.1 + P'.1 - 1 ≤ Q.1 ∧ P.2 + P'.2 ≤ Q.2 := by
  intro P hP P' hP' h
  obtain ⟨Q, hQ, h1, h2⟩ := hD P.swap (Ch_swap P hP) P'.swap (Ch_swap _ hP') (by simpa using h)
  exact ⟨Q.swap, Ch_swap Q hQ, by simpa using h2, by simpa using h1⟩

/-- The mixed case AO of Lemma D. -/
lemma dropSub_AO {u : ℝ} {w : List ℝ} (hw : ∀ v ∈ w, 0 ≤ v ∧ v ≤ 1 / 2) (hu : 0 ≤ u ∧ u ≤ 1 / 2)
    (ih : DropSub w) {R R' : ℝ × ℝ} (hR : R ∈ Ch w) (hR' : R' ∈ Ch w)
    (hc : (andMap u R).1 + (orMap u R').1 ≤ 1)
    (hd : ¬ (andMap u R).2 + (orMap u R').2 ≤ 1) :
    ∃ Q ∈ Ch (u :: w), (andMap u R).1 + (orMap u R').1 ≤ Q.1 ∧
      (andMap u R).2 + (orMap u R').2 - 1 ≤ Q.2 := by
  obtain ⟨a1, b1, c1⟩ := Ch_bounds hw R hR
  obtain ⟨a2, b2, c2⟩ := Ch_bounds hw R' hR'
  simp only [andMap, orMap] at hc hd ⊢
  obtain ⟨hu0, hu1⟩ := hu
  by_cases h : u * R'.2 ≤ (1 - u) * (1 - R.2)
  · exact ⟨(1, 0), one_zero_mem _, by linarith, by nlinarith⟩
  · have hbb : 1 < R.2 + R'.2 := by
      by_contra hc'
      push Not at hc'
      nlinarith [mul_nonneg hu0 (by linarith : (0:ℝ) ≤ 1 - R.2 - R'.2),
        mul_nonneg (by linarith : (0:ℝ) ≤ 1 - 2 * u) (by linarith : (0:ℝ) ≤ 1 - R.2)]
    obtain ⟨Z, hZ, z1, z2⟩ := ih R hR R' hR' (by linarith)
    refine ⟨orMap u Z, or_mem hZ, ?_, ?_⟩ <;> simp only [orMap]
    · nlinarith [mul_le_mul_of_nonneg_left z1 (by linarith : (0:ℝ) ≤ 1 - u),
        mul_nonneg (by linarith : (0:ℝ) ≤ 1 - 2 * u) a1]
    · nlinarith [mul_le_mul_of_nonneg_left z2 hu0,
        mul_nonneg (by linarith : (0:ℝ) ≤ 1 - 2 * u) (by linarith : (0:ℝ) ≤ 1 - R.2)]

/-- **Lemma D (drop-subadditivity)**, paper Lemma (STEP8 Lemma D): for weights in `[0,1/2]` (any order),
if `P, P' ∈ Ch w` and `c + c' ≤ 1` then some `Q ∈ Ch w` dominates `(c + c', d + d' - 1)`. -/
theorem dropSub {w : List ℝ} (hw : ∀ u ∈ w, 0 ≤ u ∧ u ≤ 1 / 2) : DropSub w := by
  induction w with
  | nil =>
    intro P hP P' hP' hc
    by_cases hd : P.2 + P'.2 ≤ 1
    · exact ⟨(1, 0), one_zero_mem _, by simpa using hc, by simp; linarith⟩
    · simp [Ch] at hP hP'
      rcases hP with rfl | rfl <;> rcases hP' with rfl | rfl <;> (try norm_num at hc) <;> (try norm_num at hd) <;>
        exact ⟨(0, 1), zero_one_mem _, by norm_num, by norm_num⟩
  | cons u w ih =>
    have hu := hw u (by simp)
    have hw' : ∀ v ∈ w, 0 ≤ v ∧ v ≤ 1 / 2 := fun v hv => hw v (by simp [hv])
    have ih := ih hw'
    have ihm := dropSub_mirror ih
    intro P hP P' hP' hc
    by_cases hd : P.2 + P'.2 ≤ 1
    · exact ⟨(1, 0), one_zero_mem _, by simpa using hc, by simp; linarith⟩
    obtain ⟨hu0, hu1⟩ := hu
    rcases mem_Ch_cons.1 hP with ⟨R, hR, rfl⟩ | ⟨R, hR, rfl⟩ <;>
      rcases mem_Ch_cons.1 hP' with ⟨R', hR', rfl⟩ | ⟨R', hR', rfl⟩
    · -- AA
      obtain ⟨a1, b1, c1⟩ := Ch_bounds hw' R hR
      obtain ⟨a2, b2, c2⟩ := Ch_bounds hw' R' hR'
      simp only [andMap] at hc hd ⊢
      by_cases ha : R.1 + R'.1 ≤ 1
      · obtain ⟨Z, hZ, z1, z2⟩ := ih R hR R' hR' ha
        refine ⟨andMap u Z, and_mem hZ, ?_, ?_⟩ <;> simp only [andMap]
        · nlinarith [mul_le_mul_of_nonneg_left z1 hu0]
        · nlinarith [mul_le_mul_of_nonneg_left z2 (by linarith : (0:ℝ) ≤ 1 - u)]
      · obtain ⟨Z, hZ, z1, z2⟩ := ihm R hR R' hR' (by linarith)
        refine ⟨orMap u Z, or_mem hZ, ?_, ?_⟩ <;> simp only [orMap]
        · nlinarith [mul_le_mul_of_nonneg_left z1 (by linarith : (0:ℝ) ≤ 1 - u),
            mul_nonneg (by linarith : (0:ℝ) ≤ 1 - 2 * u) (by linarith : (0:ℝ) ≤ R.1 + R'.1 - 1)]
        · nlinarith [mul_le_mul_of_nonneg_left z2 hu0,
            mul_nonneg (by linarith : (0:ℝ) ≤ 1 - 2 * u) (by linarith : (0:ℝ) ≤ 1 - R.2 - R'.2)]
    · exact dropSub_AO hw' ⟨hu0, hu1⟩ ih hR hR' hc hd
    · obtain ⟨Q, hQ, h1, h2⟩ := dropSub_AO hw' ⟨hu0, hu1⟩ ih hR' hR (by linarith) (by intro h; apply hd; linarith)
      exact ⟨Q, hQ, by linarith, by linarith⟩
    · -- OO
      obtain ⟨a1, b1, c1⟩ := Ch_bounds hw' R hR
      obtain ⟨a2, b2, c2⟩ := Ch_bounds hw' R' hR'
      simp only [orMap] at hd
      exfalso; apply hd; nlinarith

/-- The two-point mixture `M_p(P,P') = ((1-p) c + p c', p d + (1-p) d')`. -/
def mix (p : ℝ) (P P' : ℝ × ℝ) : ℝ × ℝ := ((1 - p) * P.1 + p * P'.1, p * P.2 + (1 - p) * P'.2)

/-- `X` is dominated by some point of `Ch w`. -/
def DomBy (w : List ℝ) (X : ℝ × ℝ) : Prop := ∃ Q ∈ Ch w, X.1 ≤ Q.1 ∧ X.2 ≤ Q.2

/-- Case (3a) of Lemma TP. -/
lemma tp_mixed {p u : ℝ} {w : List ℝ} (hw : ∀ v ∈ w, 0 ≤ v ∧ v ≤ 1 / 2) (hu : 0 ≤ u) (hup : u ≤ p)
    (hp : p ≤ 1 / 2) {R R' : ℝ × ℝ} (hR : R ∈ Ch w) (hR' : R' ∈ Ch w)
    (hcond : p * (1 - u) * R'.1 + (1 - p) * u * R.1 ≤ p * (1 - u)) :
    DomBy (p :: u :: w) (mix p (andMap u R) (orMap u R')) := by
  obtain ⟨a1, b1, c1⟩ := Ch_bounds hw R hR
  obtain ⟨a2, b2, c2⟩ := Ch_bounds hw R' hR'
  have hp0 : 0 ≤ p := le_trans hu hup
  have hq : 0 ≤ 1 - p := by linarith
  have hu1 : 0 ≤ 1 - u := by linarith
  simp only [DomBy, mix, andMap, orMap]
  by_cases h : (1 - p) * u * R'.2 ≤ p * (1 - u) * (1 - R.2)
  · refine ⟨andMap p (orMap u (1, 0)), and_mem (or_mem (one_zero_mem w)), ?_, ?_⟩ <;>
      simp only [andMap, orMap] <;> nlinarith
  · have hpu : (1 - p) * u * (1 - R.2) ≤ p * (1 - u) * (1 - R.2) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    have hqu : 0 ≤ (1 - p) * u := mul_nonneg hq hu
    have hbb : 1 < R.2 + R'.2 := by
      by_contra hc'
      push Not at hc'
      nlinarith [mul_nonneg hqu (by linarith : (0:ℝ) ≤ 1 - R.2 - R'.2)]
    obtain ⟨Z, hZ, z1, z2⟩ := dropSub hw R hR R' hR' (by linarith)
    refine ⟨andMap p (orMap u Z), and_mem (or_mem hZ), ?_, ?_⟩ <;> simp only [andMap, orMap]
    · have hpu1 : 0 ≤ p * (1 - u) := mul_nonneg hp0 hu1
      nlinarith [mul_le_mul_of_nonneg_left z1 hpu1, mul_nonneg (by linarith : (0:ℝ) ≤ p - u) a1]
    · nlinarith [mul_le_mul_of_nonneg_left z2 hqu,
        mul_nonneg (by linarith : (0:ℝ) ≤ p - u) (by linarith : (0:ℝ) ≤ 1 - R.2)]

/-- **Lemma TP (two-point inequality)**, STEP8: for `p ∈ (0,1/2]` and weights `w'` in `(0,p]`, for
`P, P' ∈ Ch w'` with `P.1 ≤ P'.1`, the mixture `M_p(P,P')` is dominated by a point of `Ch(p, w')`. -/
theorem twoPoint {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) {w : List ℝ} (hw : ∀ u ∈ w, 0 < u ∧ u ≤ p) :
    ∀ P ∈ Ch w, ∀ P' ∈ Ch w, P.1 ≤ P'.1 → DomBy (p :: w) (mix p P P') := by
  induction w with
  | nil =>
    intro P hP P' hP' hle
    simp [Ch] at hP hP'
    rcases hP with rfl | rfl <;> rcases hP' with rfl | rfl <;> norm_num at hle
    · exact ⟨andMap p (0, 1), and_mem (zero_one_mem _), by simp [mix, andMap], by simp [mix, andMap]⟩
    · exact ⟨andMap p (1, 0), and_mem (one_zero_mem _), by simp [mix, andMap], by simp [mix, andMap]⟩
    · exact ⟨orMap p (1, 0), or_mem (one_zero_mem _), by simp [mix, orMap], by simp [mix, orMap]⟩
  | cons u w ih =>
    obtain ⟨hu0, hup⟩ := hw u (by simp)
    have hwp : ∀ v ∈ w, 0 < v ∧ v ≤ p := fun v hv => hw v (by simp [hv])
    have hw' : ∀ v ∈ w, 0 ≤ v ∧ v ≤ 1 / 2 := fun v hv => ⟨(hwp v hv).1.le, (hwp v hv).2.trans hp⟩
    have ih := ih hwp
    have hq : 0 ≤ 1 - p := by linarith
    have hu1 : 0 ≤ 1 - u := by linarith
    -- Case 1: both in the AND half
    have hAA : ∀ R ∈ Ch w, ∀ R' ∈ Ch w, R.1 ≤ R'.1 →
        DomBy (p :: u :: w) (mix p (andMap u R) (andMap u R')) := by
      intro R hR R' hR' hle
      obtain ⟨Q', hQ', q1, q2⟩ := ih R hR R' hR' hle
      simp only [mix] at q1 q2
      rcases mem_Ch_cons.1 hQ' with ⟨Z, hZ, rfl⟩ | ⟨Z, hZ, rfl⟩
      · refine ⟨andMap p (andMap u Z), and_mem (and_mem hZ), ?_, ?_⟩ <;>
          simp only [mix, andMap] at q1 q2 ⊢
        · nlinarith [mul_le_mul_of_nonneg_left q1 hu0.le]
        · nlinarith [mul_le_mul_of_nonneg_left q2 hu1]
      · obtain ⟨z1, z2, z3⟩ := Ch_bounds hw' Z hZ
        refine ⟨andMap p (orMap u Z), and_mem (or_mem hZ), ?_, ?_⟩ <;>
          simp only [mix, andMap, orMap] at q1 q2 ⊢
        · nlinarith [mul_le_mul_of_nonneg_left q1 hu0.le,
            mul_nonneg (by linarith : (0:ℝ) ≤ p - u) z1]
        · nlinarith [mul_le_mul_of_nonneg_left q2 hu1,
            mul_nonneg (by linarith : (0:ℝ) ≤ p - u) (by linarith : (0:ℝ) ≤ 1 - Z.2)]
    -- Case 2: both in the OR half
    have hOO : ∀ R ∈ Ch w, ∀ R' ∈ Ch w, R.1 ≤ R'.1 →
        DomBy (p :: u :: w) (mix p (orMap u R) (orMap u R')) := by
      intro R hR R' hR' hle
      obtain ⟨Q', hQ', q1, q2⟩ := ih R hR R' hR' hle
      simp only [mix] at q1 q2
      rcases mem_Ch_cons.1 hQ' with ⟨Z, hZ, rfl⟩ | ⟨Z, hZ, rfl⟩
      · obtain ⟨z1, z2, z3⟩ := Ch_bounds hw' Z hZ
        refine ⟨orMap p (andMap u Z), or_mem (and_mem hZ), ?_, ?_⟩ <;>
          simp only [mix, andMap, orMap] at q1 q2 ⊢
        · nlinarith [mul_le_mul_of_nonneg_left q1 hu1,
            mul_nonneg (by linarith : (0:ℝ) ≤ p - u) (by linarith : (0:ℝ) ≤ 1 - Z.1)]
        · nlinarith [mul_le_mul_of_nonneg_left q2 hu0.le,
            mul_nonneg (by linarith : (0:ℝ) ≤ p - u) z2]
      · refine ⟨orMap p (orMap u Z), or_mem (or_mem hZ), ?_, ?_⟩ <;>
          simp only [mix, orMap] at q1 q2 ⊢
        · nlinarith [mul_le_mul_of_nonneg_left q1 hu1]
        · nlinarith [mul_le_mul_of_nonneg_left q2 hu0.le]
    intro P hP P' hP' hle
    rcases mem_Ch_cons.1 hP with ⟨R, hR, rfl⟩ | ⟨R, hR, rfl⟩ <;>
      rcases mem_Ch_cons.1 hP' with ⟨R', hR', rfl⟩ | ⟨R', hR', rfl⟩
    · refine hAA R hR R' hR' ?_
      simp only [andMap] at hle
      exact le_of_mul_le_mul_left hle hu0
    · -- Case 3: AND then OR
      obtain ⟨a1, b1, c1⟩ := Ch_bounds hw' R hR
      obtain ⟨a2, b2, c2⟩ := Ch_bounds hw' R' hR'
      by_cases h3a : p * (1 - u) * R'.1 + (1 - p) * u * R.1 ≤ p * (1 - u)
      · exact tp_mixed hw' hu0.le hup hp hR hR' h3a
      by_cases h3b : p * (1 - u) * R.2 + (1 - p) * u * R'.2 ≤ p * (1 - u)
      · obtain ⟨Q, hQ, h1, h2⟩ := tp_mixed hw' hu0.le hup hp (Ch_swap R' hR') (Ch_swap R hR)
          (by simpa using h3b)
        refine ⟨Q.swap, Ch_swap Q hQ, ?_, ?_⟩ <;>
          simp only [mix, andMap, orMap, Prod.fst_swap, Prod.snd_swap] at h1 h2 ⊢ <;> linarith
      exfalso
      have hk : 0 ≤ p * (1 - u) - (1 - p) * u := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left (by linarith : R'.1 + R.2 ≤ 2 - R.1 - R'.2)
        (mul_nonneg hp0.le hu1), mul_nonneg hk (by linarith : (0:ℝ) ≤ R.1 + R'.2)]
    · -- OR then AND: forces P.1 = P'.1 = u
      obtain ⟨a1, b1, c1⟩ := Ch_bounds hw' R hR
      obtain ⟨a2, b2, c2⟩ := Ch_bounds hw' R' hR'
      simp only [andMap, orMap] at hle
      have e1 : u + (1 - u) * R.1 = u := by nlinarith
      have e2 : u * R'.1 = u := by nlinarith
      by_cases h2 : (orMap u R).2 ≤ (andMap u R').2
      · obtain ⟨Q, hQ, h1, h2'⟩ := hAA R' hR' R' hR' le_rfl
        refine ⟨Q, hQ, ?_, ?_⟩ <;> simp only [mix, andMap, orMap] at h1 h2' h2 ⊢ <;> nlinarith
      · obtain ⟨Q, hQ, h1, h2'⟩ := hOO R hR R hR le_rfl
        refine ⟨Q, hQ, ?_, ?_⟩ <;> simp only [mix, andMap, orMap] at h1 h2' h2 ⊢ <;> nlinarith
    · refine hOO R hR R' hR' ?_
      simp only [orMap] at hle
      have : (1 - u) * R.1 ≤ (1 - u) * R'.1 := by linarith
      exact le_of_mul_le_mul_left this (by linarith)

/-! ## Product measure, up-sets, sections -/

/-- Product weight of a set: `μ(S) = ∏_{i ∈ S} w_i ∏_{i ∉ S} (1 - w_i)`. -/
def wt {K : ℕ} (w : Fin K → ℝ) (S : Finset (Fin K)) : ℝ := ∏ i, if i ∈ S then w i else 1 - w i

/-- Product measure of a family: `μ(F) = ∑_{S ∈ F} μ(S)`. -/
def mu {K : ℕ} (w : Fin K → ℝ) (F : Finset (Finset (Fin K))) : ℝ := ∑ S ∈ F, wt w S

/-- `wt` agrees with the displayed formula `∏_{i∈S} w_i · ∏_{i∉S} (1-w_i)`. -/
lemma wt_eq {K : ℕ} (w : Fin K → ℝ) (S : Finset (Fin K)) :
    wt w S = (∏ i ∈ S, w i) * ∏ i ∈ univ \ S, (1 - w i) := by
  rw [wt, Finset.prod_ite]
  congr 1
  · congr 1; ext i; simp
  · congr 1; ext i; simp

/-- Up-set (monotone family). -/
def IsUpSet {K : ℕ} (F : Finset (Finset (Fin K))) : Prop := ∀ X ∈ F, ∀ Y, X ⊆ Y → Y ∈ F

/-- Cross-intersecting pair. -/
def CrossInt {K : ℕ} (F G : Finset (Finset (Fin K))) : Prop := ∀ X ∈ F, ∀ Y ∈ G, (X ∩ Y).Nonempty

lemma CrossInt.symm {K : ℕ} {F G : Finset (Finset (Fin K))} (h : CrossInt F G) : CrossInt G F := by
  intro X hX Y hY; rw [inter_comm]; exact h Y hY X hX

/-- Lift of a subset of `Fin K` to `Fin (K+1)` avoiding `0`. -/
def lift {K : ℕ} (T : Finset (Fin K)) : Finset (Fin (K + 1)) := T.map (Fin.succEmb K)

/-- Tail of a subset of `Fin (K+1)`. -/
def tl {K : ℕ} (S : Finset (Fin (K + 1))) : Finset (Fin K) := univ.filter (fun j => j.succ ∈ S)

@[simp] lemma zero_not_mem_lift {K : ℕ} (T : Finset (Fin K)) : (0 : Fin (K + 1)) ∉ lift T := by
  simp [lift, Fin.succ_ne_zero]

@[simp] lemma succ_mem_lift {K : ℕ} (T : Finset (Fin K)) (j : Fin K) : j.succ ∈ lift T ↔ j ∈ T := by
  simp [lift]

@[simp] lemma tl_lift {K : ℕ} (T : Finset (Fin K)) : tl (lift T) = T := by ext j; simp [tl]

@[simp] lemma tl_insert_lift {K : ℕ} (T : Finset (Fin K)) : tl (insert 0 (lift T)) = T := by
  ext j; simp [tl, Fin.succ_ne_zero]

@[simp] lemma mem_tl {K : ℕ} (S : Finset (Fin (K + 1))) (j : Fin K) : j ∈ tl S ↔ j.succ ∈ S := by
  simp [tl]

lemma tl_mono {K : ℕ} {S S' : Finset (Fin (K + 1))} (h : S ⊆ S') : tl S ⊆ tl S' := by
  intro j hj; simp only [mem_tl] at hj ⊢; exact h hj

/-- Split of `Finset (Fin (K+1))` as `Bool × Finset (Fin K)`. -/
def splitEquiv (K : ℕ) : Bool × Finset (Fin K) ≃ Finset (Fin (K + 1)) where
  toFun x := if x.1 then insert 0 (lift x.2) else lift x.2
  invFun S := (decide (0 ∈ S), tl S)
  left_inv x := by
    rcases x with ⟨b, T⟩
    cases b <;> simp
  right_inv S := by
    ext x
    induction x using Fin.cases with
    | zero => by_cases h : (0 : Fin (K + 1)) ∈ S <;> simp [h]
    | succ j => by_cases h : (0 : Fin (K + 1)) ∈ S <;> simp [h, Fin.succ_ne_zero]

lemma sum_split {K : ℕ} (g : Finset (Fin (K + 1)) → ℝ) :
    ∑ S, g S = ∑ T, g (lift T) + ∑ T, g (insert 0 (lift T)) := by
  rw [← (splitEquiv K).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  simp [splitEquiv, add_comm]

lemma wt_lift {K : ℕ} (w : Fin (K + 1) → ℝ) (T : Finset (Fin K)) :
    wt w (lift T) = (1 - w 0) * wt (fun j => w j.succ) T := by
  simp [wt, Fin.prod_univ_succ]

lemma wt_insert_lift {K : ℕ} (w : Fin (K + 1) → ℝ) (T : Finset (Fin K)) :
    wt w (insert 0 (lift T)) = w 0 * wt (fun j => w j.succ) T := by
  simp [wt, Fin.prod_univ_succ, Fin.succ_ne_zero]

/-- The `0`-section `F_0 = {T : T ∈ F, 1 ∉ T}` (coordinate `0` absent). -/
def sec0 {K : ℕ} (F : Finset (Finset (Fin (K + 1)))) : Finset (Finset (Fin K)) :=
  univ.filter (fun T => lift T ∈ F)

/-- The `1`-section `F_1 = {T : T ∪ {0} ∈ F}` (coordinate `0` present). -/
def sec1 {K : ℕ} (F : Finset (Finset (Fin (K + 1)))) : Finset (Finset (Fin K)) :=
  univ.filter (fun T => insert 0 (lift T) ∈ F)

lemma mu_eq_sum_ite {K : ℕ} (w : Fin K → ℝ) (F : Finset (Finset (Fin K))) :
    mu w F = ∑ S, if S ∈ F then wt w S else 0 := by
  rw [mu, Finset.sum_ite_mem, Finset.univ_inter]

/-- Measure decomposition along the first coordinate: `μ F = (1-w_1) μ F_0 + w_1 μ F_1`. -/
theorem mu_decomp {K : ℕ} (w : Fin (K + 1) → ℝ) (F : Finset (Finset (Fin (K + 1)))) :
    mu w F = (1 - w 0) * mu (fun j => w j.succ) (sec0 F) + w 0 * mu (fun j => w j.succ) (sec1 F) := by
  rw [mu_eq_sum_ite, sum_split, mu, mu, sec0, sec1, Finset.sum_filter, Finset.sum_filter,
    Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl (fun T _ => ?_) <;> split_ifs <;>
    simp [wt_lift, wt_insert_lift]

lemma wt_nonneg {K : ℕ} {w : Fin K → ℝ} (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (S : Finset (Fin K)) :
    0 ≤ wt w S := by
  apply Finset.prod_nonneg; intro i _; split_ifs
  · exact (hw i).1
  · linarith [(hw i).2]

lemma mu_mono {K : ℕ} {w : Fin K → ℝ} (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) {F G : Finset (Finset (Fin K))}
    (h : F ⊆ G) : mu w F ≤ mu w G :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun S _ _ => wt_nonneg hw S)

lemma mu_empty {K : ℕ} (w : Fin K → ℝ) : mu w ∅ = 0 := by simp [mu]

lemma mu_univ {K : ℕ} (w : Fin K → ℝ) : mu w univ = 1 := by
  induction K with
  | zero => simp [mu, wt]
  | succ K ih =>
    rw [mu_decomp]
    have h0 : sec0 (univ : Finset (Finset (Fin (K + 1)))) = univ := by ext; simp [sec0]
    have h1 : sec1 (univ : Finset (Finset (Fin (K + 1)))) = univ := by ext; simp [sec1]
    rw [h0, h1, ih]; ring

lemma mu_le_one {K : ℕ} {w : Fin K → ℝ} (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (F : Finset (Finset (Fin K))) :
    mu w F ≤ 1 := (mu_univ w) ▸ mu_mono hw (subset_univ F)

/-- **Section reduction** (STEP1 / NOTE sec. 3.1 in the two-set case). For cross-intersecting up-sets
`F, G` on `Fin (K+1)`, the sections are up-sets with `F_0 ⊆ F_1`, `G_0 ⊆ G_1`, the pairs `(F_0, G_1)` and
`(F_1, G_0)` are cross-intersecting, and `μ F = (1-w_1) μ F_0 + w_1 μ F_1` (same for `G`). -/
theorem section_reduction {K : ℕ} {F G : Finset (Finset (Fin (K + 1)))} (hF : IsUpSet F)
    (hG : IsUpSet G) (hFG : CrossInt F G) :
    IsUpSet (sec0 F) ∧ IsUpSet (sec1 F) ∧ IsUpSet (sec0 G) ∧ IsUpSet (sec1 G) ∧
    sec0 F ⊆ sec1 F ∧ sec0 G ⊆ sec1 G ∧
    CrossInt (sec0 F) (sec1 G) ∧ CrossInt (sec1 F) (sec0 G) := by
  have up0 : ∀ H : Finset (Finset (Fin (K + 1))), IsUpSet H → IsUpSet (sec0 H) := by
    intro H hH X hX Y hXY
    simp only [sec0, mem_filter, mem_univ, true_and] at hX ⊢
    exact hH _ hX _ (Finset.map_subset_map.2 hXY)
  have up1 : ∀ H : Finset (Finset (Fin (K + 1))), IsUpSet H → IsUpSet (sec1 H) := by
    intro H hH X hX Y hXY
    simp only [sec1, mem_filter, mem_univ, true_and] at hX ⊢
    exact hH _ hX _ (Finset.insert_subset_insert _ (Finset.map_subset_map.2 hXY))
  have sub : ∀ H : Finset (Finset (Fin (K + 1))), IsUpSet H → sec0 H ⊆ sec1 H := by
    intro H hH X hX
    simp only [sec0, sec1, mem_filter, mem_univ, true_and] at hX ⊢
    exact hH _ hX _ (Finset.subset_insert _ _)
  have cross : ∀ (A B : Finset (Finset (Fin (K + 1)))), CrossInt A B → CrossInt (sec0 A) (sec1 B) := by
    intro A B hAB X hX Y hY
    simp only [sec0, sec1, mem_filter, mem_univ, true_and] at hX hY
    obtain ⟨z, hz⟩ := hAB _ hX _ hY
    rw [mem_inter] at hz
    induction z using Fin.cases with
    | zero => exact absurd hz.1 (zero_not_mem_lift X)
    | succ j =>
      refine ⟨j, mem_inter.2 ⟨(succ_mem_lift X j).1 hz.1, ?_⟩⟩
      have := hz.2
      rw [mem_insert] at this
      rcases this with h | h
      · exact absurd h (Fin.succ_ne_zero j)
      · exact (succ_mem_lift Y j).1 h
  exact ⟨up0 F hF, up1 F hF, up0 G hG, up1 G hG, sub F hF, sub G hG, cross F G hFG,
    (cross G F hFG.symm).symm⟩

/-! ## Attainment (easy direction) -/

/-- `x_1 ∧ F'`: sets containing coordinate `0` whose tail lies in `F'`. -/
def andFam {K : ℕ} (F : Finset (Finset (Fin K))) : Finset (Finset (Fin (K + 1))) :=
  univ.filter (fun S => 0 ∈ S ∧ tl S ∈ F)

/-- `x_1 ∨ G'`: sets containing coordinate `0` or whose tail lies in `G'`. -/
def orFam {K : ℕ} (G : Finset (Finset (Fin K))) : Finset (Finset (Fin (K + 1))) :=
  univ.filter (fun S => 0 ∈ S ∨ tl S ∈ G)

lemma andFam_up {K : ℕ} {F : Finset (Finset (Fin K))} (hF : IsUpSet F) : IsUpSet (andFam F) := by
  intro X hX Y hXY
  simp only [andFam, mem_filter, mem_univ, true_and] at hX ⊢
  exact ⟨hXY hX.1, hF _ hX.2 _ (tl_mono hXY)⟩

lemma orFam_up {K : ℕ} {G : Finset (Finset (Fin K))} (hG : IsUpSet G) : IsUpSet (orFam G) := by
  intro X hX Y hXY
  simp only [orFam, mem_filter, mem_univ, true_and] at hX ⊢
  rcases hX with h | h
  · exact Or.inl (hXY h)
  · exact Or.inr (hG _ h _ (tl_mono hXY))

lemma cross_and_or {K : ℕ} {F G : Finset (Finset (Fin K))} (h : CrossInt F G) :
    CrossInt (andFam F) (orFam G) := by
  intro X hX Y hY
  simp only [andFam, orFam, mem_filter, mem_univ, true_and] at hX hY
  rcases hY with h0 | hY
  · exact ⟨0, mem_inter.2 ⟨hX.1, h0⟩⟩
  · obtain ⟨j, hj⟩ := h _ hX.2 _ hY
    rw [mem_inter, mem_tl, mem_tl] at hj
    exact ⟨j.succ, mem_inter.2 hj⟩

lemma mu_andFam {K : ℕ} (w : Fin (K + 1) → ℝ) (F : Finset (Finset (Fin K))) :
    mu w (andFam F) = w 0 * mu (fun j => w j.succ) F := by
  rw [mu_decomp]
  have h0 : sec0 (andFam F) = ∅ := by ext T; simp [sec0, andFam]
  have h1 : sec1 (andFam F) = F := by ext T; simp [sec1, andFam]
  rw [h0, h1, mu_empty]; ring

lemma mu_orFam {K : ℕ} (w : Fin (K + 1) → ℝ) (G : Finset (Finset (Fin K))) :
    mu w (orFam G) = w 0 + (1 - w 0) * mu (fun j => w j.succ) G := by
  rw [mu_decomp]
  have h0 : sec0 (orFam G) = G := by ext T; simp [sec0, orFam]
  have h1 : sec1 (orFam G) = univ := by ext T; simp [sec1, orFam]
  rw [h0, h1, mu_univ]; ring

/-- **Attainment** (Theorem A(i), easy direction; NOTE sec. 1 / STEP8 Thm 4): every point of the prefix
chain `Ch(w)` is `(μ F, μ G)` for a cross-intersecting pair of up-sets (the prefix-chain / lex families
`x_1 o_1 (x_2 o_2 (…))`). No ordering or upper bound on the weights is needed. -/
theorem attainment : ∀ (K : ℕ) (w : Fin K → ℝ), ∀ Q ∈ Ch (List.ofFn w),
    ∃ F G : Finset (Finset (Fin K)), IsUpSet F ∧ IsUpSet G ∧ CrossInt F G ∧
      mu w F = Q.1 ∧ mu w G = Q.2 := by
  intro K
  induction K with
  | zero =>
    intro w Q hQ
    simp [Ch] at hQ
    rcases hQ with rfl | rfl
    · refine ⟨∅, univ, by intro X hX; simp at hX, by intro X _ Y _; exact mem_univ Y,
        by intro X hX; simp at hX, by simp [mu_empty], mu_univ w⟩
    · refine ⟨univ, ∅, by intro X _ Y _; exact mem_univ Y, by intro X hX; simp at hX,
        by intro X _ Y hY; simp at hY, mu_univ w, by simp [mu_empty]⟩
  | succ K ih =>
    intro w Q hQ
    rw [List.ofFn_succ] at hQ
    rcases mem_Ch_cons.1 hQ with ⟨R, hR, rfl⟩ | ⟨R, hR, rfl⟩
    · obtain ⟨F, G, hF, hG, hFG, h1, h2⟩ := ih (fun j => w j.succ) R hR
      refine ⟨andFam F, orFam G, andFam_up hF, orFam_up hG, cross_and_or hFG, ?_, ?_⟩
      · rw [mu_andFam, h1]; rfl
      · rw [mu_orFam, h2]; rfl
    · obtain ⟨F, G, hF, hG, hFG, h1, h2⟩ := ih (fun j => w j.succ) R hR
      refine ⟨orFam F, andFam G, orFam_up hF, andFam_up hG, (cross_and_or hFG.symm).symm, ?_, ?_⟩
      · rw [mu_orFam, h1]; rfl
      · rw [mu_andFam, h2]; rfl

/-! ## Domination (hard direction) -/

/-- **Theorem A(i), domination** (paper Theorem A(i); STEP8 Theorem 4 via STEP5's reduction, STEP1 shifting
not needed here): for weights `w_1 ≥ … ≥ w_K` in `(0,1/2]` and cross-intersecting up-sets `F, G` on `Fin K`,
`(μ F, μ G)` is dominated by a point of the prefix chain `Ch(w)`. -/
theorem domination : ∀ (K : ℕ) (w : Fin K → ℝ), (∀ i, 0 < w i ∧ w i ≤ 1 / 2) → Antitone w →
    ∀ F G : Finset (Finset (Fin K)), IsUpSet F → IsUpSet G → CrossInt F G →
      ∃ Q ∈ Ch (List.ofFn w), mu w F ≤ Q.1 ∧ mu w G ≤ Q.2 := by
  intro K
  induction K with
  | zero =>
    intro w _ _ F G _ _ hFG
    have hall : ∀ X : Finset (Fin 0), X = ∅ := fun X => Finset.eq_empty_of_isEmpty X
    have hw1 : ∀ i, 0 ≤ w i ∧ w i ≤ 1 := fun i => i.elim0
    by_cases hF : F = ∅
    · exact ⟨(0, 1), by simp [Ch], by simp [hF, mu_empty], by simpa using mu_le_one hw1 G⟩
    · have hG : G = ∅ := by
        obtain ⟨X, hX⟩ := Finset.ne_empty_iff_nonempty.1 hF
        ext Y; simp only [Finset.notMem_empty, iff_false]; intro hY
        obtain ⟨z, _⟩ := hFG X hX Y hY
        exact z.elim0
      exact ⟨(1, 0), by simp [Ch], by simpa using mu_le_one hw1 F, by simp [hG, mu_empty]⟩
  | succ K ih =>
    intro w hw hanti F G hF hG hFG
    set p := w 0 with hpdef
    set w' : Fin K → ℝ := fun j => w j.succ with hw'def
    have hw1 : ∀ i, 0 ≤ w' i ∧ w' i ≤ 1 := fun i =>
      ⟨(hw i.succ).1.le, (hw i.succ).2.trans (by norm_num)⟩
    obtain ⟨u0F, u1F, u0G, u1G, sF, sG, c01, c10⟩ := section_reduction hF hG hFG
    obtain ⟨P, hP, hP1, hP2⟩ := ih w' (fun i => hw i.succ)
      (fun i j hij => hanti (Fin.succ_le_succ_iff.2 hij)) _ _ u0F u1G c01
    obtain ⟨P', hP', hP'1, hP'2⟩ := ih w' (fun i => hw i.succ)
      (fun i j hij => hanti (Fin.succ_le_succ_iff.2 hij)) _ _ u1F u0G c10
    have mF := mu_mono hw1 sF
    have mG := mu_mono hw1 sG
    have hTP := twoPoint (hw 0).1 (hw 0).2 (w := List.ofFn w') (by
      intro u hu
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hu
      exact ⟨(hw i.succ).1, hanti (Fin.zero_le _)⟩)
    rw [List.ofFn_succ]
    rw [mu_decomp, mu_decomp]
    have hp0 : 0 ≤ p := (hw 0).1.le
    have hq : 0 ≤ 1 - p := by linarith [(hw 0).2]
    change ∃ Q ∈ Ch (p :: List.ofFn w'), (1 - p) * mu w' (sec0 F) + p * mu w' (sec1 F) ≤ Q.1 ∧
      (1 - p) * mu w' (sec0 G) + p * mu w' (sec1 G) ≤ Q.2
    by_cases h1 : P'.1 ≤ P.1
    · obtain ⟨Q, hQ, q1, q2⟩ := hTP P hP P hP le_rfl
      simp only [mix] at q1 q2
      refine ⟨Q, hQ, ?_, ?_⟩ <;> nlinarith
    by_cases h2 : P.2 ≤ P'.2
    · obtain ⟨Q, hQ, q1, q2⟩ := hTP P' hP' P' hP' le_rfl
      simp only [mix] at q1 q2
      refine ⟨Q, hQ, ?_, ?_⟩ <;> nlinarith
    · obtain ⟨Q, hQ, q1, q2⟩ := hTP P hP P' hP' (by linarith)
      simp only [mix] at q1 q2
      refine ⟨Q, hQ, ?_, ?_⟩
      · nlinarith [mul_le_mul_of_nonneg_left hP1 hq, mul_le_mul_of_nonneg_left hP'1 hp0]
      · nlinarith [mul_le_mul_of_nonneg_left hP'2 hq, mul_le_mul_of_nonneg_left hP2 hp0]

/-! ## Exact instance `K = 3`, `w = (1/2, 1/3, 1/5)` -/

/-- `Ch` commutes with the cast `ℚ → ℝ`. -/
lemma Ch_cast (w : List ℚ) :
    Ch (w.map (fun q : ℚ => (q : ℝ))) = (Ch w).map (Prod.map (fun q : ℚ => (q : ℝ)) (fun q : ℚ => (q : ℝ))) := by
  induction w with
  | nil => simp [Ch]
  | cons u w ih =>
    simp only [List.map_cons, Ch, ih, List.map_append, List.map_map]
    congr 1 <;> refine List.map_congr_left (fun P _ => ?_) <;> simp [andMap, orMap]

/-- The 9 distinct prefix-chain points for `w = (1/2,1/3,1/5)` (the arithmetic weights `1/l`, `l = 2,3,5`). -/
def chain235 : List (ℚ × ℚ) :=
  [(0, 1), (1/30, 11/15), (1/6, 2/3), (7/30, 8/15), (1/2, 1/2), (8/15, 7/30), (2/3, 1/6),
    (11/15, 1/30), (1, 0)]

/-- Kernel-checked (`decide`) listing of `Ch(1/2, 1/3, 1/5)` over `ℚ` (16 entries, 9 distinct). -/
theorem Ch_235 : Ch ([1/2, 1/3, 1/5] : List ℚ) =
    [(0, 1), (1/30, 11/15), (1/30, 11/15), (1/6, 2/3), (1/6, 2/3), (7/30, 8/15), (7/30, 8/15),
      (1/2, 1/2), (1/2, 1/2), (8/15, 7/30), (8/15, 7/30), (2/3, 1/6), (2/3, 1/6),
      (11/15, 1/30), (11/15, 1/30), (1, 0)] := by decide +kernel

/-- Kernel-checked: the 9 points of `chain235` form a strict staircase (pairwise incomparable, Fact F3). -/
theorem chain235_antichain : ∀ P ∈ chain235, ∀ Q ∈ chain235, P.1 < Q.1 → Q.2 < P.2 := by decide +kernel

/-- **Instance of Theorem A(i)** for `K = 3`, `w = (1/2,1/3,1/5)`: for cross-intersecting up-sets `F, G`
on `Fin 3`, `(μF, μG)` is dominated by one of the 9 listed points; each listed point is attained. -/
theorem frontier_235 (F G : Finset (Finset (Fin 3))) (hF : IsUpSet F) (hG : IsUpSet G)
    (hFG : CrossInt F G) :
    ∃ P ∈ chain235, mu ![1/2, 1/3, 1/5] F ≤ (P.1 : ℝ) ∧ mu ![1/2, 1/3, 1/5] G ≤ (P.2 : ℝ) := by
  have hw : List.ofFn (![1/2, 1/3, 1/5] : Fin 3 → ℝ) =
      ([1/2, 1/3, 1/5] : List ℚ).map (fun q : ℚ => (q : ℝ)) := by
    simp [List.ofFn_succ]
  obtain ⟨Q, hQ, h1, h2⟩ := domination 3 ![1/2, 1/3, 1/5]
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num)
    F G hF hG hFG
  rw [hw, Ch_cast, Ch_235] at hQ
  simp only [List.mem_map] at hQ
  obtain ⟨P, hP, rfl⟩ := hQ
  refine ⟨P, ?_, h1, h2⟩
  simp only [chain235]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP ⊢
  rcases hP with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]

theorem attained_235 : ∀ P ∈ chain235, ∃ F G : Finset (Finset (Fin 3)), IsUpSet F ∧ IsUpSet G ∧
    CrossInt F G ∧ mu ![1/2, 1/3, 1/5] F = (P.1 : ℝ) ∧ mu ![1/2, 1/3, 1/5] G = (P.2 : ℝ) := by
  intro P hP
  have hw : List.ofFn (![1/2, 1/3, 1/5] : Fin 3 → ℝ) =
      ([1/2, 1/3, 1/5] : List ℚ).map (fun q : ℚ => (q : ℝ)) := by
    simp [List.ofFn_succ]
  apply attainment 3 ![1/2, 1/3, 1/5] (Prod.map (fun q : ℚ => (q : ℝ)) (fun q : ℚ => (q : ℝ)) P)
  rw [hw, Ch_cast, Ch_235]
  apply List.mem_map_of_mem
  simp only [chain235, List.mem_cons, List.not_mem_nil, or_false] at hP ⊢
  rcases hP with h | h | h | h | h | h | h | h | h <;> simp [h]

#print axioms domination
#print axioms attainment
#print axioms section_reduction
#print axioms dropSub
#print axioms twoPoint
#print axioms Ch_235
#print axioms chain235_antichain
#print axioms frontier_235
#print axioms attained_235

end DensityFrontiers.TwoSet
