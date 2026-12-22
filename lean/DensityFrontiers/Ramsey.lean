import Mathlib

/-!
# Ramsey–Goldbach: the algebraic / combinatorial / numerical core (paper 2)

Source: `v11_run/run6h_1219/lanes/L3` (STEP2 = Theorem C, STEP4 = Theorem C', EXT_STEPk = Theorem K,
SECOND_CHECK*.md).

This file does **not** formalize the analytic part of the argument. The analytic inputs
* (I1) fixed-modulus PNT in arithmetic progressions,
* (I2) almost-all binary Goldbach asymptotic (Montgomery–Vaughan),
* (I2') (I2) with a fixed congruence condition on one prime (fixed-modulus Lavrik / M–V mean square),
and the conversion C4 (per-class measure `ν_c` to natural density, scale averaging) enter only as
explicit hypotheses of the final assembly theorems. What is proved here, sorry-free:

1. the monochromatic-count identity `1[same colour] = (1 + a b)/2` (weighted sums);
2. the exact class `L¹`-deviation identity of Step C2;
3. the one-class extremal inequality (C3), with explicit `η`;
4. the Bessel / contrast step over orthogonal contrasts (STEP4 (b)), in the division-free form used;
5. the eigenvalues of the kernels in `span{I, J, P}` (STEP4 (c)) and the tail lemma (STEP4 (d));
6. the finite exact eigenvalue check of STEP4 (e) over all `3^9` head eigenvectors (kernel `decide`),
   and the exact constants `29/1960`, `951/1960`, `7/15`, `e* = 31599394707101837754277/9855964130512500000000000`;
7. Theorem K's simplex-vector identity, Bernoulli `L¹` identity, the `C3_k` algebra, and the exact constant
   `θ₃ ≥ 1083521006181442720712903/3285321376837500000000000`.
-/

open Finset BigOperators

namespace DensityFrontiers.Ramsey

/-! ## 1. Monochromatic-count identity -/

/-- For colours `a, b ∈ {±1}`: `1[a = b] = (1 + a b)/2`. (Paper: the 2-colour identity behind
`r_mono = (r + Σ φ_p φ_q)/2`.) -/
theorem same_colour_indicator {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    (if a = b then (1 : ℝ) else 0) = (1 + a * b) / 2 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

/-- **Paper Lemma (monochromatic count).** For a 2-colouring `φ` with values `±1`, any finite family of
pairs `(p i, q i)` and any weights `w i` (e.g. `w = log p log q`, or `w = 1`),
`Σ_{same colour} w = (Σ w + Σ w φ(p) φ(q)) / 2`. With `w = 1` this is `r_mono = (r + Σ φ_p φ_q)/2`. -/
theorem mono_count_identity {P ι : Type*} (s : Finset ι) (p q : ι → P) (φ : P → ℝ)
    (hφ : ∀ x, φ x = 1 ∨ φ x = -1) (w : ι → ℝ) :
    ∑ i ∈ s, (if φ (p i) = φ (q i) then w i else 0)
      = ((∑ i ∈ s, w i) + ∑ i ∈ s, w i * (φ (p i) * φ (q i))) / 2 := by
  rw [← sum_add_distrib, sum_div]
  refine sum_congr rfl fun i _ => ?_
  have h := same_colour_indicator (hφ (p i)) (hφ (q i))
  by_cases hpq : φ (p i) = φ (q i)
  · simp only [hpq, if_true] at h ⊢; linear_combination w i * h
  · simp only [hpq, if_false] at h ⊢; linear_combination w i * h

/-! ## 2. Step C2: exact class `L¹` deviation -/

/-- For `e = ±1` and `|g| ≤ 1`: `|e - g| = 1 - e g`. -/
theorem abs_sign_sub {e g : ℝ} (he : e = 1 ∨ e = -1) (hg : |g| ≤ 1) : |e - g| = 1 - e * g := by
  rw [abs_le] at hg
  rcases he with rfl | rfl
  · rw [abs_of_nonneg (by linarith)]; ring
  · rw [abs_of_nonpos (by linarith)]; ring

/-- **Paper Step C2 (identity form).** If `e_i = ±1` with weights `w_i ≥ 0` of total `W > 0` and weighted
mean `g = (Σ w e)/W`, then `Σ w |e - g| = W (1 - g²)`. (A `±1` variable has `E|e - Ee| = 1 - (Ee)²`.) -/
theorem weighted_abs_dev_sign {ι : Type*} (s : Finset ι) (w e : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (he : ∀ i ∈ s, e i = 1 ∨ e i = -1) (hW : 0 < ∑ i ∈ s, w i) :
    ∑ i ∈ s, w i * |e i - (∑ j ∈ s, w j * e j) / (∑ j ∈ s, w j)|
      = (∑ i ∈ s, w i) * (1 - ((∑ j ∈ s, w j * e j) / (∑ j ∈ s, w j)) ^ 2) := by
  set W := ∑ j ∈ s, w j
  set g := (∑ j ∈ s, w j * e j) / W
  have hgW : g * W = ∑ j ∈ s, w j * e j := by simp only [g]; field_simp
  have hg : |g| ≤ 1 := by
    rw [abs_div, abs_of_pos hW, div_le_one hW]
    calc |∑ j ∈ s, w j * e j| ≤ ∑ j ∈ s, |w j * e j| := abs_sum_le_sum_abs _ _
      _ = W := by
        refine sum_congr rfl fun j hj => ?_
        rcases he j hj with h | h <;> simp [h, abs_of_nonneg (hw j hj)]
  calc ∑ i ∈ s, w i * |e i - g| = ∑ i ∈ s, (w i - g * (w i * e i)) := by
        refine sum_congr rfl fun i hi => ?_
        rw [abs_sign_sub (he i hi) hg]; ring
    _ = W - g * (g * W) := by rw [sum_sub_distrib, ← mul_sum, hgW]
    _ = W * (1 - g ^ 2) := by ring

/-- **Paper Step C2 (product form).** For two residue classes with prime sets `S, T`, weights `λ ≥ 0`,
colours `φ = ±1`, `Ψ_x = Σ_S λ`, `Φ_x = Σ_S λ φ`, `f_x = Φ_x/Ψ_x` (and likewise for `y`):
`Σ_{p ∈ S, q ∈ T} λ_p λ_q |φ_p φ_q - f_x f_y| = Ψ_x Ψ_y (1 - f_x² f_y²)`. -/
theorem class_pair_abs_dev {P : Type*} (S T : Finset P) (lam φ : P → ℝ) (hlam : ∀ p, 0 ≤ lam p)
    (hφ : ∀ p, φ p = 1 ∨ φ p = -1) (hS : 0 < ∑ p ∈ S, lam p) (hT : 0 < ∑ q ∈ T, lam q) :
    ∑ p ∈ S, ∑ q ∈ T, lam p * lam q *
        |φ p * φ q - ((∑ p ∈ S, lam p * φ p) / ∑ p ∈ S, lam p) *
                      ((∑ q ∈ T, lam q * φ q) / ∑ q ∈ T, lam q)|
      = (∑ p ∈ S, lam p) * (∑ q ∈ T, lam q) *
        (1 - ((∑ p ∈ S, lam p * φ p) / ∑ p ∈ S, lam p) ^ 2 *
             ((∑ q ∈ T, lam q * φ q) / ∑ q ∈ T, lam q) ^ 2) := by
  have key := weighted_abs_dev_sign (S ×ˢ T) (fun x => lam x.1 * lam x.2) (fun x => φ x.1 * φ x.2)
    (fun x _ => mul_nonneg (hlam _) (hlam _))
    (fun x _ => by rcases hφ x.1 with h1 | h1 <;> rcases hφ x.2 with h2 | h2 <;> simp [h1, h2])
    (by rw [sum_product, ← sum_mul_sum]; exact mul_pos hS hT)
  simp only [sum_product] at key
  have h1 : ∑ x ∈ S, ∑ y ∈ T, lam x * lam y = (∑ p ∈ S, lam p) * (∑ q ∈ T, lam q) :=
    (sum_mul_sum _ _ _ _).symm
  have h2 : ∑ x ∈ S, ∑ y ∈ T, lam x * lam y * (φ x * φ y)
      = (∑ p ∈ S, lam p * φ p) * (∑ q ∈ T, lam q * φ q) := by
    rw [sum_mul_sum]; refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [h1, h2] at key
  have hmean : (∑ p ∈ S, lam p * φ p) * (∑ q ∈ T, lam q * φ q) /
      ((∑ p ∈ S, lam p) * (∑ q ∈ T, lam q)) =
      ((∑ p ∈ S, lam p * φ p) / ∑ p ∈ S, lam p) * ((∑ q ∈ T, lam q * φ q) / ∑ q ∈ T, lam q) := by
    rw [mul_div_mul_comm]
  rw [hmean] at key
  rw [key]; ring

/-! ## 3. Step C3: the one-class extremal inequality -/

section C3
variable {ι : Type*} (s : Finset ι) (ν ψ : ι → ℝ)

/-- **Paper Step C3 (i)** (Markov on `1 - ψ`). On a finite probability space (`ν ≥ 0`, `Σ ν = 1`) with
`ψ ≤ 1`, mean `μ`, the mass `δ` of `D_η = {ψ < -1 + 2η}` satisfies `δ (2 - 2η) ≤ 1 - μ`. -/
theorem c3_markov (η : ℝ) (hν : ∀ i ∈ s, 0 ≤ ν i) (hsum : ∑ i ∈ s, ν i = 1) (hψ : ∀ i ∈ s, ψ i ≤ 1) :
    (∑ i ∈ s.filter (fun i => ψ i < -1 + 2 * η), ν i) * (2 - 2 * η) ≤ 1 - ∑ i ∈ s, ν i * ψ i := by
  have : 1 - ∑ i ∈ s, ν i * ψ i = ∑ i ∈ s, ν i * (1 - ψ i) := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hsum]
  rw [this, sum_mul]
  calc ∑ i ∈ s.filter (fun i => ψ i < -1 + 2 * η), ν i * (2 - 2 * η)
      ≤ ∑ i ∈ s.filter (fun i => ψ i < -1 + 2 * η), ν i * (1 - ψ i) := by
        refine sum_le_sum fun i hi => ?_
        rw [mem_filter] at hi
        exact mul_le_mul_of_nonneg_left (by linarith [hi.2]) (hν i hi.1)
    _ ≤ ∑ i ∈ s, ν i * (1 - ψ i) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ =>
          mul_nonneg (hν i hi) (by linarith [hψ i hi])

/-- **Paper Step C3 (ii)** (deviation is twice the negative part). Same setting (no upper bound on `ψ`
needed): `2 δ (1 + μ - 2η) ≤ Σ ν |ψ - μ|`. -/
theorem c3_deviation (η : ℝ) (hν : ∀ i ∈ s, 0 ≤ ν i) (hsum : ∑ i ∈ s, ν i = 1) :
    2 * (∑ i ∈ s.filter (fun i => ψ i < -1 + 2 * η), ν i) * (1 + (∑ i ∈ s, ν i * ψ i) - 2 * η)
      ≤ ∑ i ∈ s, ν i * |ψ i - ∑ j ∈ s, ν j * ψ j| := by
  set μ := ∑ j ∈ s, ν j * ψ j
  have hzero : ∑ i ∈ s, ν i * (ψ i - μ) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hsum, one_mul]; simp [μ]
  have habs : ∑ i ∈ s, ν i * |ψ i - μ| = 2 * ∑ i ∈ s, ν i * max (μ - ψ i) 0 := by
    have : ∀ i ∈ s, ν i * |ψ i - μ| = 2 * (ν i * max (μ - ψ i) 0) + ν i * (ψ i - μ) := by
      intro i _
      rcases le_total μ (ψ i) with h | h
      · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
      · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
    rw [sum_congr rfl this, sum_add_distrib, hzero, ← mul_sum]; ring
  rw [habs, mul_assoc, sum_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∑ i ∈ s.filter (fun i => ψ i < -1 + 2 * η), ν i * (1 + μ - 2 * η)
      ≤ ∑ i ∈ s.filter (fun i => ψ i < -1 + 2 * η), ν i * max (μ - ψ i) 0 := by
        refine sum_le_sum fun i hi => ?_
        rw [mem_filter] at hi
        exact mul_le_mul_of_nonneg_left (le_trans (by linarith [hi.2]) (le_max_left _ _)) (hν i hi.1)
    _ ≤ ∑ i ∈ s, ν i * max (μ - ψ i) 0 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ =>
          mul_nonneg (hν i hi) (le_max_right _ _)

end C3

/-- **Paper Step C3, algebraic part.** With `a = 1 - m₂`, `Var = m₂ - μ² ≥ 0`, `-1 < μ ≤ 1`:
`B = a/(2(1+μ)) ≤ (1 - μ)/2 - Var/4`. (Also `B ≤ A = (1-μ)/2`, so `min(A,B) = B`.) -/
theorem c3_algebra {μ m2 : ℝ} (hμ1 : -1 < μ) (hμ2 : μ ≤ 1) (hvar : μ ^ 2 ≤ m2) :
    (1 - m2) / (2 * (1 + μ)) ≤ (1 - μ) / 2 - (m2 - μ ^ 2) / 4 := by
  have h : 0 < 1 + μ := by linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 hvar) (by linarith : (0:ℝ) ≤ 1 - μ)]

/-- **Paper Step C3 (combined, explicit `η`).** If the class `L¹` deviation is at most `a = 1 - m₂`
(the output of C2 + (I2')), `m₂ ≥ μ²` and `μ ≤ 1`, then
`δ (1 + μ - 2η) ≤ (1 + μ) ((1 - μ)/2 - Var/4)`. At `η → 0` this is `δ ≤ (1-μ)/2 - Var/4` (C3). -/
theorem c3_combined {δ μ m2 η dev : ℝ} (hμ2 : μ ≤ 1) (hvar : μ ^ 2 ≤ m2)
    (hdev : 2 * δ * (1 + μ - 2 * η) ≤ dev) (hdev' : dev ≤ 1 - m2) :
    δ * (1 + μ - 2 * η) ≤ (1 + μ) * ((1 - μ) / 2 - (m2 - μ ^ 2) / 4) := by
  nlinarith [mul_nonneg (sub_nonneg.2 hvar) (by linarith : (0:ℝ) ≤ 1 - μ)]

/-- **Paper Steps C4/C6 (assembly over classes).** If every class `c` of a finite nonempty set `E` has
`δ_c ≤ (1 - μ_c)/2 - Var_c/4` and the class average of `μ_c + Var_c/2` is `≥ -2e`, then the class average
of `δ_c` is `≤ 1/2 + e`. -/
theorem class_average_bound {κ : Type*} (E : Finset κ) (hE : E.Nonempty) (δ μ V : κ → ℝ) (e : ℝ)
    (hc : ∀ c ∈ E, δ c ≤ (1 - μ c) / 2 - V c / 4)
    (havg : -2 * e ≤ (∑ c ∈ E, (μ c + V c / 2)) / E.card) :
    (∑ c ∈ E, δ c) / E.card ≤ 1 / 2 + e := by
  have hcard : (0 : ℝ) < E.card := by exact_mod_cast hE.card_pos
  rw [le_div_iff₀ hcard] at havg
  rw [div_le_iff₀ hcard]
  have h1 : ∑ c ∈ E, δ c ≤ ∑ c ∈ E, ((1 - μ c) / 2 - V c / 4) := sum_le_sum hc
  have h2 : ∑ c ∈ E, ((1 - μ c) / 2 - V c / 4) = E.card / 2 - (∑ c ∈ E, (μ c + V c / 2)) / 2 := by
    rw [sum_sub_distrib, ← sum_div, ← sum_div, sum_sub_distrib, sum_const, nsmul_eq_mul, sum_add_distrib,
      ← sum_div]; ring
  nlinarith

/-! ## 4. Bessel over orthogonal contrasts (STEP4 (b)) -/

/-- **Paper STEP4 (b), division-free Bessel.** On a finite weighted space (`ν ≥ 0`), if the contrasts
`e_l` (`l ∈ L`) are pairwise orthogonal (`Σ ν e_l e_k = 0`, `l ≠ k`), then for all reals `t_l`
`Σ_l (2 t_l ⟨Z, e_l⟩ - t_l² ‖e_l‖²) ≤ ‖Z‖²` (all norms `ν`-weighted). Proof: `0 ≤ ‖Z - Σ t_l e_l‖²`. -/
theorem bessel_contrast {ι κ : Type*} (s : Finset ι) (L : Finset κ) (ν Z : ι → ℝ) (e : κ → ι → ℝ)
    (t : κ → ℝ) (hν : ∀ i ∈ s, 0 ≤ ν i)
    (horth : ∀ l ∈ L, ∀ k ∈ L, l ≠ k → ∑ i ∈ s, ν i * e l i * e k i = 0) :
    ∑ l ∈ L, (2 * t l * (∑ i ∈ s, ν i * Z i * e l i) - t l ^ 2 * ∑ i ∈ s, ν i * e l i ^ 2)
      ≤ ∑ i ∈ s, ν i * Z i ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ν i * (Z i - ∑ l ∈ L, t l * e l i) ^ 2 :=
    sum_nonneg fun i hi => mul_nonneg (hν i hi) (sq_nonneg _)
  have hexp : ∀ i, ν i * (Z i - ∑ l ∈ L, t l * e l i) ^ 2 =
      ν i * Z i ^ 2 - ∑ l ∈ L, 2 * t l * (ν i * Z i * e l i)
        + ∑ l ∈ L, ∑ k ∈ L, t l * t k * (ν i * e l i * e k i) := by
    intro i
    have hsq : (∑ l ∈ L, t l * e l i) ^ 2 = ∑ l ∈ L, ∑ k ∈ L, (t l * e l i) * (t k * e k i) := by
      rw [sq, sum_mul_sum]
    have h2 : ∑ l ∈ L, 2 * t l * (ν i * Z i * e l i) = 2 * ν i * Z i * ∑ l ∈ L, t l * e l i := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    have h3 : ∑ l ∈ L, ∑ k ∈ L, t l * t k * (ν i * e l i * e k i)
        = ν i * ∑ l ∈ L, ∑ k ∈ L, (t l * e l i) * (t k * e k i) := by
      rw [mul_sum]; refine sum_congr rfl fun _ _ => ?_; rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [h2, h3, ← hsq]; ring
  have hcross : ∑ i ∈ s, ∑ l ∈ L, ∑ k ∈ L, t l * t k * (ν i * e l i * e k i)
      = ∑ l ∈ L, t l ^ 2 * ∑ i ∈ s, ν i * e l i ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun l hl => ?_
    rw [sum_comm, sum_eq_single_of_mem l hl]
    · rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    · intro k hk hkl
      rw [← mul_sum, horth l hl k hk (Ne.symm hkl), mul_zero]
  simp only [hexp, sum_add_distrib, sum_sub_distrib] at h0
  rw [hcross, sum_comm] at h0
  have h4 : ∑ l ∈ L, ∑ i ∈ s, 2 * t l * (ν i * Z i * e l i) = ∑ l ∈ L, 2 * t l * ∑ i ∈ s, ν i * Z i * e l i :=
    sum_congr rfl fun _ _ => (mul_sum _ _ _).symm
  rw [h4] at h0
  rw [sum_sub_distrib]; linarith

/-- **Paper STEP4 (b), variance form.** On a finite probability space, with centred pairwise orthogonal
contrasts `e_l`, `Var Z ≥ Σ_l (2 t_l Cov(Z, e_l) - t_l² Var e_l)` for all `t_l`. -/
theorem bessel_variance {ι κ : Type*} (s : Finset ι) (L : Finset κ) (ν Z : ι → ℝ) (e : κ → ι → ℝ)
    (t : κ → ℝ) (hν : ∀ i ∈ s, 0 ≤ ν i) (hcent : ∀ l ∈ L, ∑ i ∈ s, ν i * e l i = 0)
    (horth : ∀ l ∈ L, ∀ k ∈ L, l ≠ k → ∑ i ∈ s, ν i * e l i * e k i = 0) :
    ∑ l ∈ L, (2 * t l * (∑ i ∈ s, ν i * Z i * e l i) - t l ^ 2 * ∑ i ∈ s, ν i * e l i ^ 2)
      ≤ ∑ i ∈ s, ν i * (Z i - ∑ j ∈ s, ν j * Z j) ^ 2 := by
  set m := ∑ j ∈ s, ν j * Z j
  have h := bessel_contrast s L ν (fun i => Z i - m) e t hν horth
  have hcov : ∀ l ∈ L, ∑ i ∈ s, ν i * (Z i - m) * e l i = ∑ i ∈ s, ν i * Z i * e l i := by
    intro l hl
    have : ∑ i ∈ s, ν i * (Z i - m) * e l i = ∑ i ∈ s, ν i * Z i * e l i - m * ∑ i ∈ s, ν i * e l i := by
      rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
    rw [this, hcent l hl, mul_zero, sub_zero]
  rwa [sum_congr rfl fun l hl => by rw [hcov l hl]] at h

/-! ## 5. Kernel spectra in `span{I, J, P}` (STEP4 (c)) and the tail lemma (STEP4 (d)) -/

/-- An operator `α I + β J + γ P` acts on a common eigenvector of `J` (eigenvalue `j`) and `P`
(eigenvalue `p`) by the scalar `α + β j + γ p`. On `ℝ^{F_l^*}`: constants have `(j, p) = (l-1, 1)`,
odd vectors `(0, -1)`, even mean-zero vectors `(0, 1)`. -/
theorem span_IJP_eigen {V : Type*} [AddCommGroup V] [Module ℝ V] (J P : V →ₗ[ℝ] V) (v : V)
    (α β γ j p : ℝ) (hJ : J v = j • v) (hP : P v = p • v) :
    α • v + β • J v + γ • P v = (α + β * j + γ * p) • v := by
  rw [hJ, hP, smul_smul, smul_smul, add_smul, add_smul]

/-- **Paper STEP4 (c), mean kernel.** `A_μ,l = (1/l)[(J - P)/(l-2) + P/(l-1)]` has eigenvalue `1/(l-1)` on
constants and relative eigenvalues `ρ = 1/(l(l-2))` (odd) and `-1/(l(l-2))` (even mean-zero). -/
theorem Amu_eigenvalues (l : ℝ) (hl : 5 ≤ l) :
    (1 / l) * (((l - 1) - 1) / (l - 2) + 1 / (l - 1)) = 1 / (l - 1) ∧
    (1 / l) * ((0 - (-1)) / (l - 2) + (-1) / (l - 1)) = 1 / (l - 1) * (1 / (l * (l - 2))) ∧
    (1 / l) * ((0 - 1) / (l - 2) + 1 / (l - 1)) = 1 / (l - 1) * (-1 / (l * (l - 2))) := by
  have h1 : l - 1 ≠ 0 := by intro h; linarith
  have h2 : l - 2 ≠ 0 := by intro h; linarith
  have h0 : l ≠ 0 := by intro h; linarith
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- **Paper STEP4 (c), contrast kernel.** `A_cov,l = (1/(l(l-2)))[I - (J - P)/(l-2)]` has relative
eigenvalues (times the top `1/(l-1)`) `γ = 0`, `(l-1)(l-3)/(l(l-2)²)` (odd), `(l-1)²/(l(l-2)²)` (even). -/
theorem Acov_eigenvalues (l : ℝ) (hl : 5 ≤ l) :
    (1 / (l * (l - 2))) * (1 - ((l - 1) - 1) / (l - 2)) = 1 / (l - 1) * 0 ∧
    (1 / (l * (l - 2))) * (1 - (0 - (-1)) / (l - 2)) = 1 / (l - 1) * ((l - 1) * (l - 3) / (l * (l - 2) ^ 2)) ∧
    (1 / (l * (l - 2))) * (1 - (0 - 1) / (l - 2)) = 1 / (l - 1) * ((l - 1) ^ 2 / (l * (l - 2) ^ 2)) := by
  have h1 : l - 1 ≠ 0 := by intro h; linarith
  have h2 : l - 2 ≠ 0 := by intro h; linarith
  have h0 : l ≠ 0 := by intro h; linarith
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- Contrast variance: `e_l = 1[a = c/2] - 1/(l-2)` uniform on `l - 2` points has
`Var e_l = (l-3)/(l-2)²`. -/
theorem contrast_variance (l : ℝ) (hl : 5 ≤ l) :
    (1 / (l - 2)) * (1 - 1 / (l - 2)) ^ 2 + ((l - 3) / (l - 2)) * (0 - 1 / (l - 2)) ^ 2
      = (l - 3) / (l - 2) ^ 2 := by
  have h2 : l - 2 ≠ 0 := by intro h; linarith
  field_simp; ring

/-- A finite product of factors each equal to `1` or of absolute value `≤ c ≤ 1` is either `1` or has
absolute value `≤ c`; in particular it lies in `[-c, 1]`. -/
theorem tail_product (c : ℝ) (hc : c ≤ 1) :
    ∀ xs : List ℝ, (∀ x ∈ xs, x = 1 ∨ |x| ≤ c) → xs.prod = 1 ∨ |xs.prod| ≤ c
  | [], _ => Or.inl rfl
  | x :: xs, h => by
    have ih := tail_product c hc xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [List.prod_cons]
    rcases h x List.mem_cons_self with hx | hx
    · rw [hx, one_mul]; exact ih
    · right
      have : |xs.prod| ≤ 1 := by
        rcases ih with h' | h'
        · rw [h']; norm_num
        · linarith
      rw [abs_mul]
      calc |x| * |xs.prod| ≤ c * 1 := mul_le_mul hx this (abs_nonneg _) (le_trans (abs_nonneg _) hx)
        _ = c := mul_one c

/-- **Paper STEP4 (d), tail lemma.** If `mn ≤ h ≤ mx`, `0 ≤ mx`, and the tail factor `τ ∈ [-c, 1]`
(`c ≥ 0`), then `h τ ≥ min(mn, -c·mx)`. -/
theorem tail_bound {h τ mn mx c : ℝ} (hmn : mn ≤ h) (hmx : h ≤ mx) (hc : 0 ≤ c)
    (hτ1 : -c ≤ τ) (hτ2 : τ ≤ 1) : min mn (-c * mx) ≤ h * τ := by
  rcases le_total 0 h with h0 | h0
  · exact le_trans (min_le_right _ _) (by nlinarith)
  · exact le_trans (min_le_left _ _) (by nlinarith)

/-! ## 6. The finite exact eigenvalue check (STEP4 (e)) -/

/-- Relative eigenvalues `ρ_l` of the mean kernel on (constant, odd, even mean-zero). -/
def rhoF (l : ℚ) : Fin 3 → ℚ := ![1, 1 / (l * (l - 2)), -1 / (l * (l - 2))]

/-- Relative eigenvalues `γ_l` of the contrast kernel on (constant, odd, even mean-zero). -/
def gamF (l : ℚ) : Fin 3 → ℚ := ![0, (l - 1) * (l - 3) / (l * (l - 2) ^ 2), (l - 1) ^ 2 / (l * (l - 2) ^ 2)]

/-- `prodRho data v = Π_l ρ_l(v_l)`. -/
def prodRho : List (ℚ × ℚ) → List (Fin 3) → ℚ
  | (l, _) :: rest, i :: v => rhoF l i * prodRho rest v
  | _, _ => 1

/-- `sumGam data v = Σ_l t_l γ_l(v_l) Π_{l' ≠ l} ρ_{l'}(v_{l'})` (Leibniz recursion). -/
def sumGam : List (ℚ × ℚ) → List (Fin 3) → ℚ
  | (l, t) :: rest, i :: v => t * gamF l i * prodRho rest v + rhoF l i * sumGam rest v
  | _, _ => 0

/-- **The relative eigenvalue of STEP4 (c)** on the head eigenvector `v`:
`λ(v) = Π_l ρ_l(v_l) + Σ_l t_l γ_l(v_l) Π_{l'≠l} ρ_{l'}(v_{l'})` (`= Πρ · (1 + Σ t γ/ρ)`). -/
def lamHead (data : List (ℚ × ℚ)) (v : List (Fin 3)) : ℚ := prodRho data v + sumGam data v

/-- Dual-number evaluation used by the checker. -/
def lamAux : ℚ × ℚ → List (ℚ × ℚ) → List (Fin 3) → ℚ
  | (P, S), (l, t) :: rest, i :: v => lamAux (P * rhoF l i, S * rhoF l i + P * (t * gamF l i)) rest v
  | (P, S), _, _ => P + S

/-- Boolean checker: every choice vector gives `m0 ≤ λ ≤ 1`. -/
def chk (m0 : ℚ) : ℚ × ℚ → List (ℚ × ℚ) → Bool
  | (P, S), [] => decide (m0 ≤ P + S) && decide (P + S ≤ 1)
  | (P, S), (l, t) :: rest =>
      [0, 1, 2].all fun i => chk m0 (P * rhoF l i, S * rhoF l i + P * (t * gamF l i)) rest

theorem lamAux_eq : ∀ (data : List (ℚ × ℚ)) (v : List (Fin 3)) (P S : ℚ), v.length = data.length →
    lamAux (P, S) data v = P * prodRho data v + S * prodRho data v + P * sumGam data v
  | [], [], P, S, _ => by simp [lamAux, prodRho, sumGam]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | (l, t) :: rest, i :: v, P, S, h => by
    simp only [List.length_cons, add_left_inj] at h
    simp only [lamAux, prodRho, sumGam]
    rw [lamAux_eq rest v _ _ h]; ring

theorem chk_sound (m0 : ℚ) : ∀ (data : List (ℚ × ℚ)) (v : List (Fin 3)) (P S : ℚ),
    chk m0 (P, S) data = true → v.length = data.length →
    m0 ≤ lamAux (P, S) data v ∧ lamAux (P, S) data v ≤ 1
  | [], [], P, S, h, _ => by
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    simpa [lamAux] using h
  | [], _ :: _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | (l, t) :: rest, i :: v, P, S, h, hl => by
    simp only [List.length_cons, add_left_inj] at hl
    simp only [chk, List.all_eq_true] at h
    have hi := h i (by fin_cases i <;> simp)
    simp only [lamAux]
    exact chk_sound m0 rest v _ _ hi hl

/-- STEP4's head primes `5, …, 31` with the contrast weights `t_l` (`t_29 = t_31 = 0`). -/
def tData2 : List (ℚ × ℚ) :=
  [(5, 36419 / 200000), (7, 129547 / 10 ^ 6), (11, 36439 / 500000), (13, 55397 / 10 ^ 6),
   (17, 29881 / 10 ^ 6), (19, 19901 / 10 ^ 6), (23, 779 / 250000), (29, 0), (31, 0)]

set_option maxRecDepth 100000 in
theorem chk_k2 : chk (-1081 / 562500) (1, 0) tData2 = true := by decide +kernel

/-- **Paper STEP4 (e), finite exact check.** For every one of the `3^9` head eigenvectors `v` (head primes
`5..31`, weights `t` of STEP4), `-1081/562500 ≤ λ_head(v) ≤ 1`. Verified by kernel evaluation. -/
theorem lamHead_bounds_k2 (v : List (Fin 3)) (hv : v.length = 9) :
    -1081 / 562500 ≤ lamHead tData2 v ∧ lamHead tData2 v ≤ 1 := by
  have h := chk_sound _ tData2 v 1 0 chk_k2 (by simpa [tData2] using hv)
  rw [lamAux_eq tData2 v 1 0 (by simpa [tData2] using hv)] at h
  simpa [lamHead] using h

/-- The minimum is attained (sharpness of the constant used): the vector "even mean-zero at 5, constant
elsewhere" has `λ_head = -1081/562500`. -/
theorem lamHead_attained_k2 : lamHead tData2 [2, 0, 0, 0, 0, 0, 0, 0, 0] = -1081 / 562500 := by
  simp [lamHead, prodRho, sumGam, tData2, rhoF, gamF]; norm_num

/-- Contrast cost `Σ_l (t_l²/2) (l-1)(l-3)/(l(l-2)²)` (STEP4 (c)). -/
def cost2 (data : List (ℚ × ℚ)) : ℚ :=
  (data.map fun lt => lt.2 ^ 2 / 2 * ((lt.1 - 1) * (lt.1 - 3) / (lt.1 * (lt.1 - 2) ^ 2))).sum

/-- **Paper Theorem C' constant.** `e* = (1081/562500 + cost)/2` equals the exact rational
`31599394707101837754277/9855964130512500000000000 = 0.0032061…`. -/
theorem eStar_value :
    (1081 / 562500 + cost2 tData2) / 2 = 31599394707101837754277 / 9855964130512500000000000 := by
  simp [cost2, tData2]; norm_num

/-- `e* < 0.0032062`, so `1/2 - e* > 0.4967`. -/
theorem eStar_numeric : (31599394707101837754277 / 9855964130512500000000000 : ℚ) < 32062 / 10 ^ 7 ∧
    (0.4967 : ℚ) < 1 / 2 - 31599394707101837754277 / 9855964130512500000000000 := by
  norm_num

/-- **Paper STEP4 (d)+(e): the full relative eigenvalue bound, uniform in `z`.** Every relative eigenvalue
of `KK` has the form `λ_head(v) · τ · s` with `τ ∈ [-1/(37·35), 1]` the tail product (primes `≥ 37`, where
`t_l = 0`) and `s ∈ {1, 1/3}` (the factor `1/3` for odd vectors at the prime 3). All are `≥ -1081/562500`. -/
theorem eigenvalue_lower_k2 (v : List (Fin 3)) (hv : v.length = 9) (τ s : ℝ)
    (hτ1 : -(1 / (37 * 35)) ≤ τ) (hτ2 : τ ≤ 1) (hs : s = 1 ∨ s = 1 / 3) :
    (-1081 / 562500 : ℝ) ≤ (lamHead tData2 v : ℝ) * τ * s := by
  obtain ⟨h1, h2⟩ := lamHead_bounds_k2 v hv
  have h1' : (-1081 / 562500 : ℝ) ≤ (lamHead tData2 v : ℝ) := by exact_mod_cast h1
  have h2' : (lamHead tData2 v : ℝ) ≤ 1 := by exact_mod_cast h2
  have ht := tail_bound h1' h2' (by norm_num : (0:ℝ) ≤ 1 / (37 * 35)) hτ1 hτ2
  have hmin : min (-1081 / 562500 : ℝ) (-(1 / (37 * 35)) * 1) = -1081 / 562500 := by norm_num
  rw [hmin] at ht
  rcases hs with rfl | rfl
  · simpa using ht
  · rcases le_total 0 ((lamHead tData2 v : ℝ) * τ) with h0 | h0 <;> nlinarith

/-- **Paper Theorem C' (reduction to the analytic inputs).** Let `missed` be the upper density of the
`η`-missed set. Hypotheses (the analytic part, NOT proved here):
* `hred`: Steps C1–C4 with (I1), (I2), (I2'): `missed ≤ 1/2 - (1/2)·X`, where `X = E_c[μ_c + Var_c/2]`
  (up to `o(1)` errors absorbed into `err`);
* `hspec`: STEP4 (b)–(c): `X ≥ u·λ - cost` for some relative eigenvalue `λ = λ_head(v)·τ·s` of `KK` and
  `u = mean f² ∈ [0, 1]` (if `λ ≥ 0` the bound with `u` is still valid since `u ≥ 0`).
Conclusion: `missed ≤ 1/2 + e* + err`, i.e. the lower density of `{N : r_mono(N) ≥ cN/log²N}` is
`≥ 1/2 - e* - err`. -/
theorem theoremCprime_core (missed X u τ s err : ℝ) (v : List (Fin 3)) (hv : v.length = 9)
    (hτ1 : -(1 / (37 * 35)) ≤ τ) (hτ2 : τ ≤ 1) (hs : s = 1 ∨ s = 1 / 3) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hred : missed ≤ 1 / 2 - X / 2 + err)
    (hspec : u * min ((lamHead tData2 v : ℝ) * τ * s) 0 - (cost2 tData2 : ℝ) ≤ X) :
    missed ≤ 1 / 2 + (31599394707101837754277 / 9855964130512500000000000 : ℝ) + err := by
  have he := eigenvalue_lower_k2 v hv τ s hτ1 hτ2 hs
  have hE : ((1081 / 562500 + cost2 tData2) / 2 : ℚ) = 31599394707101837754277 / 9855964130512500000000000 :=
    eStar_value
  have hE' : ((1081 / 562500 : ℝ) + (cost2 tData2 : ℝ)) / 2 =
      31599394707101837754277 / 9855964130512500000000000 := by
    have := congrArg (fun q : ℚ => (q : ℝ)) hE
    push_cast at this
    exact this
  have hm : (-1081 / 562500 : ℝ) ≤ min ((lamHead tData2 v : ℝ) * τ * s) 0 := le_min he (by norm_num)
  have hm0 : min ((lamHead tData2 v : ℝ) * τ * s) 0 ≤ 0 := min_le_right _ _
  have : u * min ((lamHead tData2 v : ℝ) * τ * s) 0 ≥ -1081 / 562500 := by nlinarith
  rw [← hE']; linarith

/-! ## 7. Theorem C (prime 5 only, STEP2) and the earlier constants -/

/-- **Paper Theorem C constants (STEP2 C5 (e)).** At `t = 3/56`: `1/15 - 32t/45 = 1/35`;
`1/35 + (16/45) t² = 29/980`; missed `≤ 1/2 + 29/1960`, lower density `951/1960`. With `t = 0`
the loss is `1/15`, giving P3's `7/15`. Without the prime 7 (`m = 60`) the loss would be `1/640`. -/
theorem theoremC_constants :
    (1 / 15 - 32 * (3 / 56) / 45 : ℚ) = 1 / 35 ∧
    (1 / 35 + 16 / 45 * (3 / 56) ^ 2 : ℚ) = 29 / 980 ∧
    (1 / 2 - (29 / 980) / 2 : ℚ) = 951 / 1960 ∧
    (1 / 2 - (1 / 15) / 2 : ℚ) = 7 / 15 := by
  norm_num

/-- **Paper STEP2 C5 (c)–(d), eigenvalues at the prime 5.** `A_t = A_μ + t A_cov` has eigenvalues
`1/4` (constant), `1/60 + 4t/45` (odd), `-1/60 + 8t/45` (χ₅) — checked from `A_μ = J/15 - P/60`,
`A_cov = (1/15)(χχᵀ + J/3 - (4/3)P)` with `J ↦ 4, 0, 0`, `P ↦ 1, -1, 1`, `χχᵀ ↦ 0, 0, 4`. The two
candidates for the minimum product eigenvalue are `4(-1/60 + 8t/45)` and `(1/4)(-1/35)·4 = -1/35`. -/
theorem prime5_eigen (t : ℚ) :
    (4 / 15 - 1 / 60) + t * ((0 + 4 / 3 - 4 / 3) / 15) = 1 / 4 ∧
    (0 / 15 - (-1) / 60) + t * ((0 + 0 - 4 / 3 * (-1)) / 15) = 1 / 60 + 4 * t / 45 ∧
    (0 / 15 - 1 / 60) + t * ((4 + 0 - 4 / 3) / 15) = -1 / 60 + 8 * t / 45 := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- **Theorem C as the head-`{5}` case of STEP4** (`t_5 = 3/28 = 2 · 3/56` in STEP4's normalisation):
the head eigenvalues are `1`, `1/15 + (3/28)(8/45) > 0`, `-1/35`; the tail (primes `≥ 7`) factor lies in
`[-1/35, 1]`, so the minimum is `-1/35`, and `(1/35 + cost)/2 = 29/1960`. -/
theorem theoremC_head5 :
    lamHead [(5, 3 / 28)] [0] = 1 ∧ 0 < lamHead [(5, 3 / 28)] [1] ∧
    lamHead [(5, 3 / 28)] [2] = -1 / 35 ∧
    (1 / 35 + cost2 [(5, 3 / 28)]) / 2 = 29 / 1960 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [lamHead, prodRho, sumGam, rhoF, gamF, cost2] <;> norm_num

/-! ## 8. Theorem K (k colours, EXT_STEPk) -/

/-- **Paper Theorem K, simplex-vector trick.** If `⟨v_i, v_j⟩ = 1` for `i = j` and `-1/(k-1)` otherwise,
then `1[i = j] = (1 + (k-1)⟨v_i, v_j⟩)/k`. -/
theorem simplex_indicator (k : ℝ) (hk : 2 ≤ k) (ip : ℝ) (same : Prop) [Decidable same]
    (hip : ip = if same then 1 else -1 / (k - 1)) :
    (if same then (1 : ℝ) else 0) = (1 + (k - 1) * ip) / k := by
  have h1 : k - 1 ≠ 0 := by intro h; linarith
  have h0 : k ≠ 0 := by intro h; linarith
  subst hip; split_ifs <;> field_simp <;> ring

/-- Simplex inner products are realised: the standard construction `v_i = √(k/(k-1)) (e_i - 𝟙/k)` in `ℝ^k`
(spanning a `(k-1)`-dimensional space) has `⟨v_i, v_j⟩ = (k/(k-1))(δ_ij - 1/k)`. -/
theorem simplex_gram (k : ℝ) (hk : 2 ≤ k) :
    k / (k - 1) * (1 - 1 / k) = 1 ∧ k / (k - 1) * (0 - 1 / k) = -1 / (k - 1) := by
  have h1 : k - 1 ≠ 0 := by intro h; linarith
  have h0 : k ≠ 0 := by intro h; linarith
  constructor <;> field_simp <;> ring

/-- **Paper Theorem K, Bernoulli `L¹` identity** (replaces C2): `E|e - P| = 2P(1-P)` for `e ~ Bernoulli(P)`. -/
theorem bernoulli_abs_dev (P : ℝ) (h0 : 0 ≤ P) (h1 : P ≤ 1) :
    P * |1 - P| + (1 - P) * |0 - P| = 2 * P * (1 - P) := by
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring

/-- **Paper Theorem K, `C3_k` algebra.** With `P = (1 + (k-1)Z)/k`, `M = E P = (1 + (k-1)μ)/k`,
`Var P = ((k-1)/k)² Var Z`, `w = (k-1)/k`: `1 - M - Var P = ((k-1)/k)(1 - μ - w Var Z)`. -/
theorem c3k_algebra (k μ VZ : ℝ) (hk : k ≠ 0) :
    1 - (1 + (k - 1) * μ) / k - ((k - 1) / k) ^ 2 * VZ = ((k - 1) / k) * (1 - μ - ((k - 1) / k) * VZ) := by
  field_simp; ring

/-- **Paper Theorem K, `C3_k` inequality** (`B ≤ A` and `M ≤ 1`): if `2 δ M ≤ dev ≤ 2(M - E P²)` and
`E P² ≥ M²`, `0 < M ≤ 1`, then `δ ≤ 1 - M - (E P² - M²)`. -/
theorem c3k_ineq {δ M EP2 dev : ℝ} (hM0 : 0 < M) (hM1 : M ≤ 1) (hvar : M ^ 2 ≤ EP2)
    (hdev : 2 * δ * M ≤ dev) (hdev' : dev ≤ 2 * (M - EP2)) : δ ≤ 1 - M - (EP2 - M ^ 2) := by
  have h : δ * M ≤ M - EP2 := by linarith
  have h2 : δ ≤ 1 - EP2 / M := by
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hM0]; nlinarith
  have h3 : EP2 / M ≥ M + (EP2 - M ^ 2) := by
    rw [ge_iff_le, le_div_iff₀ hM0]; nlinarith [mul_nonneg (sub_nonneg.2 hvar) (by linarith : (0:ℝ) ≤ 1 - M)]
  linarith

/-- Theorem K's head data for `k = 3` (weights `τ_l`, EXT_STEPk table). -/
def tData3 : List (ℚ × ℚ) :=
  [(5, 22777 / 125000), (7, 129633 / 10 ^ 6), (11, 72927 / 10 ^ 6), (13, 2789 / 50000),
   (17, 3009 / 10 ^ 5), (19, 501 / 25000), (23, 81 / 25000), (29, 0), (31, 0)]

set_option maxRecDepth 100000 in
theorem chk_k3 : chk (-1897 / 990000) (1, 0) tData3 = true := by decide +kernel

/-- **Paper Theorem K, finite exact check (k = 3).** Every head eigenvalue with Theorem K's `k = 3`
weights satisfies `-1897/990000 ≤ λ_head(v) ≤ 1`. -/
theorem lamHead_bounds_k3 (v : List (Fin 3)) (hv : v.length = 9) :
    -1897 / 990000 ≤ lamHead tData3 v ∧ lamHead tData3 v ≤ 1 := by
  have h := chk_sound _ tData3 v 1 0 chk_k3 (by simpa [tData3] using hv)
  rw [lamAux_eq tData3 v 1 0 (by simpa [tData3] using hv)] at h
  simpa [lamHead] using h

/-- **Paper Theorem K constant (k = 3).** With cost factor `1/(4w)`, `w = 2/3`:
`e_w = (1897/990000 + cost_w)/2 = 11586119431057279287097/4380428502450000000000000` and
`θ₃ ≥ 1/3 - (4/3) e_w = 1083521006181442720712903/3285321376837500000000000 = 0.329806…`.
(The tail term `1/1295 < 1897/990000`, so the head minimum is the global minimum.) -/
theorem thetaThree_value :
    let costw : ℚ := (tData3.map fun lt => lt.2 ^ 2 / (4 * (2 / 3)) *
        ((lt.1 - 1) * (lt.1 - 3) / (lt.1 * (lt.1 - 2) ^ 2))).sum
    (1 / (37 * 35) : ℚ) < 1897 / 990000 ∧
    (1897 / 990000 + costw) / 2 = 11586119431057279287097 / 4380428502450000000000000 ∧
    1 / 3 - 4 / 3 * ((1897 / 990000 + costw) / 2) = 1083521006181442720712903 / 3285321376837500000000000 ∧
    (0.3298 : ℚ) < 1083521006181442720712903 / 3285321376837500000000000 := by
  simp [tData3]; norm_num

/-- **Paper Theorem K (reduction to analytic inputs and the spectral step).** If
`missed ≤ ((k-1)/k)(1 - X) + err` (C1–C4 for `k` colours, with (I1),(I2),(I2')) and `X ≥ -2 e_w`
(spectral step + finite check), then the lower density is `≥ 1/k - (2(k-1)/k) e_w - err`. -/
theorem theoremK_core (k missed X ew err : ℝ) (hk : 2 ≤ k)
    (hred : missed ≤ (k - 1) / k * (1 - X) + err) (hX : -2 * ew ≤ X) :
    1 - missed ≥ 1 / k - 2 * (k - 1) / k * ew - err := by
  have hk0 : 0 < k := by linarith
  have hw : 0 ≤ (k - 1) / k := div_nonneg (by linarith) hk0.le
  have h1 : (k - 1) / k * (1 - X) ≤ (k - 1) / k * (1 + 2 * ew) := mul_le_mul_of_nonneg_left (by linarith) hw
  have h2 : 1 - (k - 1) / k * (1 + 2 * ew) = 1 / k - 2 * (k - 1) / k * ew := by field_simp; ring
  linarith

end DensityFrontiers.Ramsey

#print axioms DensityFrontiers.Ramsey.mono_count_identity
#print axioms DensityFrontiers.Ramsey.class_pair_abs_dev
#print axioms DensityFrontiers.Ramsey.c3_markov
#print axioms DensityFrontiers.Ramsey.c3_deviation
#print axioms DensityFrontiers.Ramsey.c3_combined
#print axioms DensityFrontiers.Ramsey.class_average_bound
#print axioms DensityFrontiers.Ramsey.bessel_variance
#print axioms DensityFrontiers.Ramsey.Amu_eigenvalues
#print axioms DensityFrontiers.Ramsey.Acov_eigenvalues
#print axioms DensityFrontiers.Ramsey.lamHead_bounds_k2
#print axioms DensityFrontiers.Ramsey.eigenvalue_lower_k2
#print axioms DensityFrontiers.Ramsey.eStar_value
#print axioms DensityFrontiers.Ramsey.theoremCprime_core
#print axioms DensityFrontiers.Ramsey.theoremC_constants
#print axioms DensityFrontiers.Ramsey.theoremC_head5
#print axioms DensityFrontiers.Ramsey.simplex_indicator
#print axioms DensityFrontiers.Ramsey.c3k_ineq
#print axioms DensityFrontiers.Ramsey.lamHead_bounds_k3
#print axioms DensityFrontiers.Ramsey.thetaThree_value
#print axioms DensityFrontiers.Ramsey.theoremK_core
