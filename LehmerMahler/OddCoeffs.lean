module

public import LehmerMahler.Defs
public import Mathlib

@[expose] public section

/-!
# Mahler Measure Lower Bound for Non-Reciprocal Odd-Coefficient Polynomials

A self-contained proof of `LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem.variants.odd`:
every non-reciprocal integer polynomial `f` (`f.reverse ≠ f`, `f.reverse ≠ -f`) whose coefficients
up to `f.natDegree` are all odd and which has `mahlerMeasureZ f > 1` satisfies
`mahlerMeasureZ f ≥ mahlerMeasureZ (X ^ 2 - X - 1)`.
-/

open Polynomial Complex Real

namespace OddMahlerProof

/- ### Section 1: Exact Mahler measure of X^2 - X - 1 (the golden ratio) -/

private lemma mahlerMeasureZ_golden :
    ∃ φ : ℝ, 1 < φ ∧ φ < 2 ∧ φ ^ 2 - φ - 1 = 0 ∧
      LehmerMahlerMeasureProblem.mahlerMeasureZ (X ^ 2 - X - 1) = φ := by
  set φ : ℝ := (1 + Real.sqrt 5) / 2
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5_gt1 : (1 : ℝ) < Real.sqrt 5 := by
    have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    nlinarith only [hsq5, hnn]
  have h5_lt3 : Real.sqrt 5 < 3 := by
    have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    nlinarith only [hsq5, hnn]
  have hφ1 : 1 < φ := by simp only [φ]; linarith
  have hφ2 : φ < 2 := by simp only [φ]; linarith
  have hφeq : φ ^ 2 - φ - 1 = 0 := by simp only [φ]; nlinarith only [hsq5]
  refine ⟨φ, hφ1, hφ2, hφeq, ?_⟩
  unfold LehmerMahlerMeasureProblem.mahlerMeasureZ LehmerMahlerMeasureProblem.mahlerMeasure
  set p : ℂ[X] := (X ^ 2 - X - 1 : ℤ[X]).map (algebraMap ℤ ℂ)
  have hp_eq : p = X ^ 2 - X - 1 := by
    simp [p, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  have hfac : p = (X - C (φ : ℂ)) * (X - C ((1 - φ : ℝ) : ℂ)) := by
    rw [hp_eq]
    have hφC : (φ : ℂ) ^ 2 - (φ : ℂ) - 1 = 0 := by exact_mod_cast hφeq
    have hC2 : C (φ : ℂ) ^ 2 - C (φ : ℂ) - 1 = 0 := by
      rw [← map_pow, ← map_sub, ← map_one C, ← map_sub, hφC, map_zero]
    have hsub : C ((1 - φ : ℝ) : ℂ) = 1 - C (φ : ℂ) := by
      push_cast; simp only [map_sub, map_one]
    rw [hsub]
    linear_combination hC2
  have hp_monic : p.Monic := by
    rw [hfac]
    exact (Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)
  rw [hp_monic.leadingCoeff, norm_one, one_mul, hfac]
  rw [Polynomial.roots_mul (by rw [← hfac]; exact hp_monic.ne_zero)]
  rw [Multiset.map_add, Multiset.prod_add, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  simp only [Multiset.map_singleton, Multiset.prod_singleton, Complex.norm_real]
  have hnorm1 : ‖φ‖ = φ := Real.norm_of_nonneg (by linarith)
  have hnorm2 : ‖1 - φ‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  rw [hnorm1, max_eq_right hφ1.le, max_eq_left hnorm2, mul_one]

private lemma ge_golden_of_inv_sq_add_inv_le_one {M φ : ℝ} (hM : 1 < M)
    (hφ1 : 1 < φ) (hφeq : φ ^ 2 - φ - 1 = 0)
    (hd : (1 / M) ^ 2 + (1 / M) ≤ 1) : φ ≤ M := by
  have hMpos : 0 < M := by linarith
  have hM2 : 1 + M ≤ M ^ 2 := by
    have h1 : ((1 / M) ^ 2 + 1 / M) * M ^ 2 ≤ 1 * M ^ 2 :=
      mul_le_mul_of_nonneg_right hd (by positivity)
    have h2 : ((1 / M) ^ 2 + 1 / M) * M ^ 2 = 1 + M := by field_simp
    linarith
  have hfac : (M - φ) * (M + φ - 1) = (M ^ 2 - M - 1) - (φ ^ 2 - φ - 1) := by ring
  have hpos : 0 < M + φ - 1 := by linarith
  nlinarith only [hM2, hφeq, hfac, hpos]

/- ### Section 2: Basic Mahler measure bounds and multiset helpers -/

private lemma multiset_norm_prod (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map (fun z : ℂ => ‖z‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma multiset_prod_le_prod_map {α : Type*} (s : Multiset α) (f g : α → ℝ)
    (h0 : ∀ x ∈ s, 0 ≤ f x) (hle : ∀ x ∈ s, f x ≤ g x) :
    (s.map f).prod ≤ (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    have ha0 : 0 ≤ f a := h0 a (Multiset.mem_cons_self a s)
    have hale : f a ≤ g a := hle a (Multiset.mem_cons_self a s)
    have hs0 : 0 ≤ (s.map f).prod := Multiset.prod_nonneg fun r hr => by
      rw [Multiset.mem_map] at hr
      obtain ⟨x, hx, rfl⟩ := hr
      exact h0 x (Multiset.mem_cons_of_mem hx)
    have hsle : (s.map f).prod ≤ (s.map g).prod :=
      ih (fun x hx => h0 x (Multiset.mem_cons_of_mem hx))
         (fun x hx => hle x (Multiset.mem_cons_of_mem hx))
    exact mul_le_mul hale hsle hs0 (le_trans ha0 hale)

private lemma mahlerMeasureZ_neg (f : ℤ[X]) :
    LehmerMahlerMeasureProblem.mahlerMeasureZ (-f) =
      LehmerMahlerMeasureProblem.mahlerMeasureZ f := by
  unfold LehmerMahlerMeasureProblem.mahlerMeasureZ LehmerMahlerMeasureProblem.mahlerMeasure
  rw [Polynomial.map_neg, Polynomial.leadingCoeff_neg, norm_neg, Polynomial.roots_neg]

private lemma mahlerMeasureZ_ge_abs_leadingCoeff (f : ℤ[X]) :
    |(f.leadingCoeff : ℝ)| ≤ LehmerMahlerMeasureProblem.mahlerMeasureZ f := by
  unfold LehmerMahlerMeasureProblem.mahlerMeasureZ LehmerMahlerMeasureProblem.mahlerMeasure
  have hprod : 1 ≤ ((f.map (algebraMap ℤ ℂ)).roots.map (fun z : ℂ => max 1 ‖z‖)).prod := by
    refine Multiset.one_le_prod fun r hr => ?_
    rw [Multiset.mem_map] at hr
    obtain ⟨z, _, rfl⟩ := hr
    exact le_max_left _ _
  have hlc : ‖(f.map (algebraMap ℤ ℂ)).leadingCoeff‖ = |(f.leadingCoeff : ℝ)| := by
    rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective]
    simp [Complex.norm_intCast]
  rw [hlc]
  nlinarith [abs_nonneg (f.leadingCoeff : ℝ)]

private lemma mahlerMeasureZ_ge_abs_coeff_zero (f : ℤ[X]) :
    |(f.coeff 0 : ℝ)| ≤ LehmerMahlerMeasureProblem.mahlerMeasureZ f := by
  unfold LehmerMahlerMeasureProblem.mahlerMeasureZ LehmerMahlerMeasureProblem.mahlerMeasure
  set fc : ℂ[X] := f.map (algebraMap ℤ ℂ)
  by_cases hf0 : fc = 0
  · have : f = 0 := (Polynomial.map_eq_zero_iff Int.cast_injective).mp hf0
    simp [this, fc]
  · have hsplit : fc.Splits := IsAlgClosed.splits fc
    have hfac := hsplit.eq_prod_roots
    have hev0 := congr_arg (Polynomial.eval 0) hfac
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod] at hev0
    have hmap0 : (Multiset.map (fun a : ℂ => X - C a) fc.roots).map (Polynomial.eval 0) =
        fc.roots.map (fun a : ℂ => -a) := by
      rw [Multiset.map_map]
      congr 1; ext a; simp
    rw [hmap0] at hev0
    have hnorm0 : ‖fc.eval 0‖ = ‖fc.leadingCoeff‖ * (fc.roots.map (fun a : ℂ => ‖a‖)).prod := by
      rw [hev0, norm_mul, multiset_norm_prod, Multiset.map_map]
      congr 2; ext a; simp
    have hfc0 : ‖fc.eval 0‖ = |(f.coeff 0 : ℝ)| := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
      simp [Complex.norm_intCast]
    have hle : (fc.roots.map (fun a : ℂ => ‖a‖)).prod ≤
        (fc.roots.map (fun a : ℂ => max 1 ‖a‖)).prod :=
      multiset_prod_le_prod_map fc.roots _ _ (fun a _ => norm_nonneg a)
        (fun a _ => le_max_right 1 ‖a‖)
    rw [← hfc0, hnorm0]
    exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)

/- ### Section 3: Taylor orthogonality and the Smyth coefficient bound -/

private lemma deriv_conj_symm {F : ℂ → ℂ} {R : ℝ} (hdiff : DifferentiableOn ℂ F (Metric.ball 0 R))
    (hconj : ∀ z ∈ Metric.ball 0 R, F (starRingEnd ℂ z) = starRingEnd ℂ (F z))
    {z : ℂ} (hz : z ∈ Metric.ball 0 R) :
    deriv F (starRingEnd ℂ z) = starRingEnd ℂ (deriv F z) := by
  have hz' : starRingEnd ℂ z ∈ Metric.ball 0 R := by
    simpa [Metric.mem_ball, dist_zero_right] using hz
  have hd1 : HasDerivAt F (deriv F z) z :=
    (hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
  have hd2 : HasDerivAt F (deriv F (starRingEnd ℂ z)) (starRingEnd ℂ z) :=
    (hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hz')).hasDerivAt
  have hcomp : Filter.Tendsto (fun t : ℝ => (t : ℂ)) (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhdsWithin 0 {(0 : ℂ)}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Complex.ofReal_ne_zero.mpr (Set.mem_compl_singleton_iff.mp ht)
  have hlim1 : Filter.Tendsto (fun t : ℝ => ((t : ℂ)⁻¹) * (F (z + (t : ℂ)) - F z))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (deriv F z)) := by
    simpa [Function.comp_def, smul_eq_mul] using hd1.tendsto_slope_zero.comp hcomp
  have hlim2 : Filter.Tendsto
      (fun t : ℝ => ((t : ℂ)⁻¹) * (F (starRingEnd ℂ z + (t : ℂ)) - F (starRingEnd ℂ z)))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (deriv F (starRingEnd ℂ z))) := by
    simpa [Function.comp_def, smul_eq_mul] using hd2.tendsto_slope_zero.comp hcomp
  have hlim1_conj : Filter.Tendsto
      (fun t : ℝ => starRingEnd ℂ (((t : ℂ)⁻¹) * (F (z + (t : ℂ)) - F z)))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (starRingEnd ℂ (deriv F z))) :=
    (Complex.continuous_conj.tendsto _).comp hlim1
  have hev : (fun t : ℝ => starRingEnd ℂ (((t : ℂ)⁻¹) * (F (z + (t : ℂ)) - F z)))
      =ᶠ[nhdsWithin 0 {(0 : ℝ)}ᶜ]
      (fun t : ℝ => ((t : ℂ)⁻¹) * (F (starRingEnd ℂ z + (t : ℂ)) - F (starRingEnd ℂ z))) := by
    have hnb : ∀ᶠ t : ℝ in nhds 0, z + (t : ℂ) ∈ Metric.ball 0 R := by
      have hcont : Continuous (fun t : ℝ => z + (t : ℂ)) := by fun_prop
      have h0 : z + ((0 : ℝ) : ℂ) ∈ Metric.ball 0 R := by simpa using hz
      exact hcont.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds h0)
    filter_upwards [nhdsWithin_le_nhds hnb] with t ht
    rw [map_mul, map_inv₀, map_sub, Complex.conj_ofReal, ← hconj _ ht, ← hconj _ hz,
      map_add, Complex.conj_ofReal]
  exact tendsto_nhds_unique hlim2 (hlim1_conj.congr' hev)

private lemma iteratedDeriv_differentiableOn {F : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s)
    (hdiff : DifferentiableOn ℂ F s) :
    ∀ n : ℕ, DifferentiableOn ℂ (iteratedDeriv n F) s
  | 0 => by simpa using hdiff
  | n + 1 => by
    rw [iteratedDeriv_succ]
    exact (iteratedDeriv_differentiableOn hs hdiff n).deriv hs

private lemma iteratedDeriv_conj_symm {F : ℂ → ℂ} {R : ℝ}
    (hdiff : DifferentiableOn ℂ F (Metric.ball 0 R))
    (hconj : ∀ z ∈ Metric.ball 0 R, F (starRingEnd ℂ z) = starRingEnd ℂ (F z)) :
    ∀ n : ℕ, ∀ z ∈ Metric.ball 0 R,
      iteratedDeriv n F (starRingEnd ℂ z) = starRingEnd ℂ (iteratedDeriv n F z) := by
  intro n
  induction n with
  | zero => intro z hz; simpa using hconj z hz
  | succ n ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    exact deriv_conj_symm (iteratedDeriv_differentiableOn Metric.isOpen_ball hdiff n) ih hz

private lemma integral_exp_int_mul_I (k : ℤ) :
    (∫ θ in (0 : ℝ)..(2 * π), Complex.exp ((k : ℂ) * (θ : ℂ) * I)) =
      if k = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have hc : (k : ℂ) * I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) I_ne_zero
    have heq : (fun θ : ℝ => Complex.exp ((k : ℂ) * (θ : ℂ) * I)) =
        (fun θ : ℝ => Complex.exp (((k : ℂ) * I) * (θ : ℂ))) := by
      ext θ; congr 1; ring
    rw [heq, integral_exp_mul_complex hc]
    have h1 : Complex.exp (((k : ℂ) * I) * ((2 * π : ℝ) : ℂ)) = 1 := by
      have hmul : ((k : ℂ) * I) * ((2 * π : ℝ) : ℂ) = (k : ℂ) * (2 * π * I) := by
        push_cast; ring
      rw [hmul]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [h1]; simp

private lemma taylor_orthogonality_of_unit_circle {F : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hdiff : DifferentiableOn ℂ F (Metric.ball 0 R))
    (hconj : ∀ z ∈ Metric.ball 0 R, F (starRingEnd ℂ z) = starRingEnd ℂ (F z))
    (hnorm : ∀ z : ℂ, ‖z‖ = 1 → ‖F z‖ = 1) :
    let a : ℕ → ℝ := fun n => (iteratedDeriv n F 0 / (n.factorial : ℂ)).re
    (∀ n : ℕ, (a n : ℂ) = iteratedDeriv n F 0 / (n.factorial : ℂ)) ∧
    (∀ m : ℕ, HasSum (fun n => a n * a (n + m)) (if m = 0 then 1 else 0)) := by
  intro a
  have h0mem : (0 : ℂ) ∈ Metric.ball 0 R := by
    simp only [Metric.mem_ball, dist_self]; linarith
  have hcoeff_cast : ∀ n : ℕ, (a n : ℂ) = iteratedDeriv n F 0 / (n.factorial : ℂ) := by
    intro n
    have hsym := iteratedDeriv_conj_symm hdiff hconj n 0 h0mem
    rw [map_zero] at hsym
    have him0 : (iteratedDeriv n F 0).im = 0 := by
      have h := congr_arg Complex.im hsym
      simp only [Complex.conj_im] at h
      linarith
    apply Complex.ext
    · rfl
    · rw [Complex.ofReal_im, ← Complex.ofReal_natCast, Complex.div_ofReal_im, him0, zero_div]
  set r : NNReal := ⟨(1 + R) / 2, by linarith⟩
  have hr1 : (1 : ℝ) < (r : ℝ) := by change (1 : ℝ) < (1 + R) / 2; linarith
  have hrR : (r : ℝ) < R := by change (1 + R) / 2 < R; linarith
  have hrpos : (0 : NNReal) < r := by exact_mod_cast (by linarith : (0 : ℝ) < (r : ℝ))
  have hsub : Metric.closedBall (0 : ℂ) (r : ℝ) ⊆ Metric.ball 0 R := by
    intro z hz
    simp only [Metric.mem_closedBall, dist_zero_right] at hz
    simp only [Metric.mem_ball, dist_zero_right]
    linarith
  set p := cauchyPowerSeries F 0 r
  have hfps : HasFPowerSeriesOnBall F p 0 r := (hdiff.mono hsub).hasFPowerSeriesOnBall hrpos
  have hp_one : ∀ n : ℕ, p n (fun _ => 1) = (a n : ℂ) := by
    intro n
    have hfact := hfps.factorial_smul (1 : ℂ) n
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul] at hfact
    rw [hcoeff_cast n]
    have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [eq_div_iff hfn, mul_comm, ← hfact]
    simp [nsmul_eq_mul]
  have hp_apply : ∀ n : ℕ, ∀ z : ℂ, p n (fun _ => z) = (a n : ℂ) * z ^ n := by
    intro n z
    have h1 : (fun _ : Fin n => z) = (fun _ : Fin n => z • (1 : ℂ)) := by ext _; simp
    rw [h1, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, hp_one n, mul_comm]
  have hsummable_abs : Summable (fun n => |a n|) := by
    have h1r : (1 : ℂ) ∈ Metric.eball (0 : ℂ) p.radius := by
      rw [Metric.mem_eball, edist_zero_right]
      calc ‖(1 : ℂ)‖ₑ = (1 : ENNReal) := by simp
        _ < (r : ENNReal) := by exact_mod_cast hr1
        _ ≤ p.radius := hfps.r_le
    have hsn := p.summable_norm_apply h1r
    have heq : (fun n => ‖p n (fun _ => 1)‖) = (fun n => |a n|) := by
      ext n; rw [hp_one n, Complex.norm_real, Real.norm_eq_abs]
    rwa [heq] at hsn
  have hhasSum_z : ∀ z : ℂ, ‖z‖ ≤ 1 → HasSum (fun n => (a n : ℂ) * z ^ n) (F z) := by
    intro z hz
    have hze : z ∈ Metric.eball (0 : ℂ) r := by
      rw [Metric.mem_eball, edist_zero_right]
      have hz' : ‖z‖ₑ ≤ (1 : ENNReal) := by rw [enorm_eq_nnnorm]; exact_mod_cast hz
      exact lt_of_le_of_lt hz' (by exact_mod_cast hr1)
    have hs := hfps.hasSum hze
    rw [zero_add] at hs
    simpa [hp_apply] using hs
  refine ⟨hcoeff_cast, ?_⟩
  intro m
  set C : ℝ := ∑' n, |a n|
  have hle_C : ∀ n, |a n| ≤ C := fun n =>
    hsummable_abs.le_tsum n (fun k _ => abs_nonneg (a k))
  set S : ℕ → ℝ → ℂ := fun N θ =>
    ∑ n ∈ Finset.range N, (a n : ℂ) * Complex.exp ((n : ℂ) * (θ : ℂ) * I)
  have hS_tendsto : ∀ θ : ℝ, Filter.Tendsto (fun N => S N θ) Filter.atTop
      (nhds (F (Complex.exp ((θ : ℂ) * I)))) := by
    intro θ
    have hz1 : ‖Complex.exp ((θ : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hhs := hhasSum_z (Complex.exp ((θ : ℂ) * I)) hz1.le
    have hEq : (fun n => (a n : ℂ) * Complex.exp ((θ : ℂ) * I) ^ n) =
        (fun n => (a n : ℂ) * Complex.exp ((n : ℂ) * (θ : ℂ) * I)) := by
      ext n; rw [← Complex.exp_nat_mul]; congr 2; ring
    rw [hEq] at hhs
    exact hhs.tendsto_sum_nat
  have hS_bound : ∀ N θ, ‖S N θ‖ ≤ C := by
    intro N θ
    calc ‖S N θ‖
        ≤ ∑ n ∈ Finset.range N, ‖(a n : ℂ) * Complex.exp ((n : ℂ) * (θ : ℂ) * I)‖ :=
          norm_sum_le _ _
      _ = ∑ n ∈ Finset.range N, |a n| := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have h1 : ‖Complex.exp ((n : ℂ) * (θ : ℂ) * I)‖ = 1 := by
            rw [show (n : ℂ) * (θ : ℂ) * I = (((n : ℝ) * θ : ℝ) : ℂ) * I by push_cast; ring]
            exact Complex.norm_exp_ofReal_mul_I _
          rw [h1, mul_one]
      _ ≤ C := hsummable_abs.sum_le_tsum _ (fun k _ => abs_nonneg (a k))
  set G : ℕ → ℝ → ℂ := fun N θ =>
    S N θ * starRingEnd ℂ (S N θ) * Complex.exp (-(m : ℂ) * (θ : ℂ) * I)
  set G_lim : ℝ → ℂ := fun θ =>
    F (Complex.exp ((θ : ℂ) * I)) * starRingEnd ℂ (F (Complex.exp ((θ : ℂ) * I))) *
      Complex.exp (-(m : ℂ) * (θ : ℂ) * I)
  have hG_tendsto_int : Filter.Tendsto (fun N => ∫ θ in (0 : ℝ)..(2 * π), G N θ)
      Filter.atTop (nhds (∫ θ in (0 : ℝ)..(2 * π), G_lim θ)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => C ^ 2) ?_ ?_ intervalIntegrable_const ?_
    · refine Filter.Eventually.of_forall fun N => ?_
      have hScont : Continuous (S N) := by
        unfold S; refine continuous_finsetSum _ fun n _ => ?_; fun_prop
      exact ((hScont.mul (Complex.continuous_conj.comp hScont)).mul (by fun_prop)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun N => Filter.Eventually.of_forall fun θ _ => ?_
      simp only [G, norm_mul, Complex.norm_conj]
      have h1 : ‖Complex.exp (-(m : ℂ) * (θ : ℂ) * I)‖ = 1 := by
        rw [show -(m : ℂ) * (θ : ℂ) * I = (((-(m : ℝ) * θ : ℝ) : ℂ) * I) by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [h1, mul_one, ← sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hS_bound N θ) 2
    · refine Filter.Eventually.of_forall fun θ _ => ?_
      exact ((hS_tendsto θ).mul ((Complex.continuous_conj.tendsto _).comp (hS_tendsto θ))).mul
        tendsto_const_nhds
  have hG_lim_eval : (∫ θ in (0 : ℝ)..(2 * π), G_lim θ) =
      if m = 0 then (2 * π : ℂ) else 0 := by
    have hfun : G_lim = fun θ : ℝ => Complex.exp (((-(m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * I) := by
      ext θ
      have hF1 : ‖F (Complex.exp ((θ : ℂ) * I))‖ = 1 :=
        hnorm _ (Complex.norm_exp_ofReal_mul_I θ)
      have hmul1 : F (Complex.exp ((θ : ℂ) * I)) *
          starRingEnd ℂ (F (Complex.exp ((θ : ℂ) * I))) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hF1]; norm_num
      simp only [G_lim, hmul1, one_mul, Int.cast_neg, Int.cast_natCast]
    rw [hfun, integral_exp_int_mul_I (-(m : ℤ))]; simp
  have hG_finite : ∀ N : ℕ, m ≤ N →
      (∫ θ in (0 : ℝ)..(2 * π), G N θ) =
        (2 * π : ℂ) * ∑ k ∈ Finset.range (N - m), ((a k * a (k + m) : ℝ) : ℂ) := by
    intro N hN
    have hexpand : ∀ θ : ℝ, G N θ =
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          ((a j * a k : ℝ) : ℂ) *
            Complex.exp ((((j : ℤ) - (k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * I) := by
      intro θ
      simp only [G, S, map_sum, map_mul, Complex.conj_ofReal]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hconj_exp : starRingEnd ℂ (Complex.exp ((k : ℂ) * (θ : ℂ) * I)) =
          Complex.exp (-(k : ℂ) * (θ : ℂ) * I) := by
        rw [← Complex.exp_conj]; congr 1
        simp only [map_mul, map_natCast, Complex.conj_ofReal, Complex.conj_I]; ring
      rw [hconj_exp]
      have hexp_add : Complex.exp ((j : ℂ) * (θ : ℂ) * I) *
          Complex.exp (-(k : ℂ) * (θ : ℂ) * I) * Complex.exp (-(m : ℂ) * (θ : ℂ) * I) =
          Complex.exp ((((j : ℤ) - (k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * I) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [Complex.ofReal_mul]
      calc (a j : ℂ) * Complex.exp ((j : ℂ) * (θ : ℂ) * I) *
            ((a k : ℂ) * Complex.exp (-(k : ℂ) * (θ : ℂ) * I)) *
            Complex.exp (-(m : ℂ) * (θ : ℂ) * I)
          = (a j : ℂ) * (a k : ℂ) *
            (Complex.exp ((j : ℂ) * (θ : ℂ) * I) *
              Complex.exp (-(k : ℂ) * (θ : ℂ) * I) *
              Complex.exp (-(m : ℂ) * (θ : ℂ) * I)) := by ring
        _ = (a j : ℂ) * (a k : ℂ) *
            Complex.exp ((((j : ℤ) - (k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * I) := by
            rw [hexp_add]
    have hGeq : (fun θ : ℝ => G N θ) = fun θ : ℝ =>
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          ((a j * a k : ℝ) : ℂ) *
            Complex.exp ((((j : ℤ) - (k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * I) :=
      funext hexpand
    rw [hGeq, intervalIntegral.integral_finsetSum]
    · have hinner_int : ∀ j ∈ Finset.range N,
          (∫ θ in (0 : ℝ)..(2 * π), ∑ k ∈ Finset.range N,
            ((a j * a k : ℝ) : ℂ) *
              Complex.exp ((((j : ℤ) - (k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * I)) =
          ∑ k ∈ Finset.range N, ((a j * a k : ℝ) : ℂ) *
            (if (j : ℤ) - (k : ℤ) - (m : ℤ) = 0 then (2 * π : ℂ) else 0) := by
        intro j _
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
        · intro k _; exact Continuous.intervalIntegrable (by fun_prop) 0 (2 * π)
      rw [Finset.sum_congr rfl hinner_int, Finset.sum_comm]
      have hinner : ∀ k ∈ Finset.range N,
          (∑ j ∈ Finset.range N, ((a j * a k : ℝ) : ℂ) *
            (if (j : ℤ) - (k : ℤ) - (m : ℤ) = 0 then (2 * π : ℂ) else 0)) =
          if k < N - m then (2 * π : ℂ) * ((a k * a (k + m) : ℝ) : ℂ) else 0 := by
        intro k _
        have hiff : ∀ j : ℕ, ((j : ℤ) - (k : ℤ) - (m : ℤ) = 0) ↔ j = k + m := by intro j; omega
        simp_rw [hiff]
        split_ifs with hk
        · have hmem : k + m ∈ Finset.range N := Finset.mem_range.mpr (by omega)
          rw [Finset.sum_eq_single (k + m)]
          · simp only [↓reduceIte]; push_cast; ring
          · intro j _ hne; simp [hne]
          · intro habs; exact absurd hmem habs
        · refine Finset.sum_eq_zero fun j hj => ?_
          have hjlt := Finset.mem_range.mp hj
          simp [show j ≠ k + m by omega]
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
      have hfilt : (Finset.range N).filter (fun k => k < N - m) = Finset.range (N - m) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt, Finset.mul_sum]
    · intro j _
      refine Continuous.intervalIntegrable ?_ 0 (2 * π)
      refine continuous_finsetSum _ fun k _ => ?_; fun_prop
  have h2pi_ne : (2 * π : ℂ) ≠ 0 := by
    exact_mod_cast (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have htend_shift : Filter.Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range N, a k * a (k + m))
      Filter.atTop (nhds (if m = 0 then (1 : ℝ) else 0)) := by
    have h1 : Filter.Tendsto (fun N : ℕ => ∫ θ in (0 : ℝ)..(2 * π), G (N + m) θ)
        Filter.atTop (nhds (if m = 0 then (2 * π : ℂ) else 0)) := by
      simpa [Function.comp_def, hG_lim_eval] using
        hG_tendsto_int.comp (Filter.tendsto_add_atTop_nat m)
    have h2 : (fun N : ℕ => ∫ θ in (0 : ℝ)..(2 * π), G (N + m) θ) =
        fun N : ℕ => (2 * π : ℂ) * ((∑ k ∈ Finset.range N, a k * a (k + m) : ℝ) : ℂ) := by
      ext N
      rw [hG_finite (N + m) (Nat.le_add_left m N), Nat.add_sub_cancel]
      simp [Complex.ofReal_sum]
    rw [h2] at h1
    have h3 := h1.const_mul (2 * π : ℂ)⁻¹
    have h4 : (fun N : ℕ => (2 * π : ℂ)⁻¹ *
        ((2 * π : ℂ) * ((∑ k ∈ Finset.range N, a k * a (k + m) : ℝ) : ℂ))) =
        fun N : ℕ => ((∑ k ∈ Finset.range N, a k * a (k + m) : ℝ) : ℂ) := by
      ext N; rw [← mul_assoc, inv_mul_cancel₀ h2pi_ne, one_mul]
    rw [h4] at h3
    have h5 : (2 * π : ℂ)⁻¹ * (if m = 0 then (2 * π : ℂ) else 0) =
        ((if m = 0 then (1 : ℝ) else 0 : ℝ) : ℂ) := by
      split_ifs
      · rw [inv_mul_cancel₀ h2pi_ne]; simp
      · simp
    rw [h5] at h3
    simpa [Function.comp_def] using (Complex.continuous_re.tendsto _).comp h3
  have hsum_norm : Summable (fun k : ℕ => ‖a k * a (k + m)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (hsummable_abs.mul_left C)
    intro k
    rw [Real.norm_eq_abs, abs_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hle_C (k + m)) (abs_nonneg _)
  exact (hasSum_iff_tendsto_nat_of_summable_norm hsum_norm).mpr htend_shift

private lemma hasSum_cauchy_schwarz {f g : ℕ → ℝ} {A B C : ℝ}
    (hf : HasSum (fun n => f n ^ 2) A) (hfg : HasSum (fun n => f n * g n) B)
    (hg : HasSum (fun n => g n ^ 2) C) : B ^ 2 ≤ A * C := by
  have hC0 : 0 ≤ C := hg.nonneg fun n => sq_nonneg (g n)
  by_cases hCzero : C = 0
  · subst hCzero
    have hg0 : ∀ n, g n = 0 := by
      intro n
      have hle : g n ^ 2 ≤ 0 := by
        simpa using sum_le_hasSum ({n} : Finset ℕ) (fun k _ => sq_nonneg (g k)) hg
      nlinarith [sq_nonneg (g n)]
    have hB0 : B = 0 := hfg.unique (by simp [hg0])
    rw [hB0]; norm_num
  · have hCpos : 0 < C := lt_of_le_of_ne hC0 (Ne.symm hCzero)
    have hcomb : HasSum (fun n => (C * f n - B * g n) ^ 2)
        (C ^ 2 * A - 2 * C * B * B + B ^ 2 * C) := by
      have h123 := ((hf.mul_left (C ^ 2)).add (hfg.mul_left (-2 * C * B))).add (hg.mul_left (B ^ 2))
      have hfun : (fun n => C ^ 2 * f n ^ 2 + (-2 * C * B) * (f n * g n) + B ^ 2 * g n ^ 2) =
          (fun n => (C * f n - B * g n) ^ 2) := by ext n; ring
      have hval : C ^ 2 * A + (-2 * C * B) * B + B ^ 2 * C =
          C ^ 2 * A - 2 * C * B * B + B ^ 2 * C := by ring
      rwa [hfun, hval] at h123
    have hnn : 0 ≤ C ^ 2 * A - 2 * C * B * B + B ^ 2 * C := hcomb.nonneg fun n => sq_nonneg _
    have hfac : C * (A * C - B ^ 2) = C ^ 2 * A - 2 * C * B * B + B ^ 2 * C := by ring
    nlinarith only [hCpos, hnn, hfac]

private lemma hasSum_sub_zero {f : ℕ → ℝ} {S : ℝ} (hf : HasSum f S) :
    HasSum (fun n => if n = 0 then 0 else f n) (S - f 0) := by
  have hfin : HasSum (fun n => if n = 0 then f n else 0) (f 0) := by
    rw [HasSum]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop ({0} : Finset ℕ)] with t ht
    rw [← Finset.sum_subset ht]
    · simp
    · intro n _ hns; simp [Finset.mem_singleton.not.mp hns]
  have hsub := hf.sub hfin
  have hfun : (fun n => f n - if n = 0 then f n else 0) =
      (fun n => if n = 0 then 0 else f n) := by ext n; split_ifs <;> ring
  rwa [hfun] at hsub

/-- Smyth's coefficient bound `|a k| ≤ 1 - a 0 ^ 2` directly from unit-circle orthogonality. -/
private lemma abs_coeff_le_one_sub_sq {a : ℕ → ℝ}
    (ha : ∀ m : ℕ, HasSum (fun n => a n * a (n + m)) (if m = 0 then 1 else 0))
    {k : ℕ} (hk : 1 ≤ k) : |a k| ≤ 1 - a 0 ^ 2 := by
  have hsq : HasSum (fun n => a n ^ 2) 1 := by simpa [sq] using ha 0
  have h0le : a 0 ^ 2 ≤ 1 := by simpa using sum_le_hasSum ({0} : Finset ℕ) (fun _ _ => sq_nonneg _) hsq
  set f : ℕ → ℝ := fun n => if n = 0 then 0 else a n
  set g : ℕ → ℝ := fun n => if n = 0 then 0 else a (n + k)
  have hf_sq : HasSum (fun n => f n ^ 2) (1 - a 0 ^ 2) := by
    have h := hasSum_sub_zero hsq
    have hfun : (fun n => if n = 0 then 0 else a n ^ 2) = (fun n => f n ^ 2) := by
      ext n; simp only [f]; split_ifs <;> ring
    rwa [hfun] at h
  have hfg : HasSum (fun n => f n * g n) (-(a 0 * a k)) := by
    have hk0 : k ≠ 0 := by omega
    have horth := ha k
    rw [if_neg hk0] at horth
    have h := hasSum_sub_zero horth
    have hfun : (fun n => if n = 0 then 0 else a n * a (n + k)) = (fun n => f n * g n) := by
      ext n; simp only [f, g]; split_ifs <;> ring
    have hval : 0 - a 0 * a (0 + k) = -(a 0 * a k) := by simp
    rwa [hfun, hval] at h
  have hg_sq : HasSum (fun n => g n ^ 2) (1 - ∑ j ∈ Finset.range (k + 1), a j ^ 2) := by
    have hshift : HasSum (fun n => a (n + k) ^ 2) (1 - ∑ j ∈ Finset.range k, a j ^ 2) :=
      (hasSum_nat_add_iff' k).mpr hsq
    have h := hasSum_sub_zero hshift
    have hfun : (fun n => if n = 0 then 0 else a (n + k) ^ 2) = (fun n => g n ^ 2) := by
      ext n; simp only [g]; split_ifs <;> ring
    have hval : 1 - ∑ j ∈ Finset.range k, a j ^ 2 - a (0 + k) ^ 2 =
        1 - ∑ j ∈ Finset.range (k + 1), a j ^ 2 := by
      rw [zero_add, Finset.sum_range_succ]; ring
    rwa [hfun, hval] at h
  have hcs := hasSum_cauchy_schwarz hf_sq hfg hg_sq
  have hpair_le : a 0 ^ 2 + a k ^ 2 ≤ ∑ j ∈ Finset.range (k + 1), a j ^ 2 := by
    have hsub : ({0, k} : Finset ℕ) ⊆ Finset.range (k + 1) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      simp only [Finset.mem_range]; omega
    have h := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => sq_nonneg (a j))
    rwa [Finset.sum_pair (by omega : (0 : ℕ) ≠ k)] at h
  have hrem_nn : 0 ≤ 1 - a 0 ^ 2 := by linarith only [h0le]
  have hcs2 : a 0 ^ 2 * a k ^ 2 ≤ (1 - a 0 ^ 2) * (1 - a 0 ^ 2 - a k ^ 2) := by
    have h1 : (-(a 0 * a k)) ^ 2 = a 0 ^ 2 * a k ^ 2 := by ring
    rw [h1] at hcs
    exact le_trans hcs (mul_le_mul_of_nonneg_left (by linarith only [hpair_le]) hrem_nn)
  have hsq_le : a k ^ 2 ≤ (1 - a 0 ^ 2) ^ 2 := by nlinarith only [hcs2]
  exact abs_le_of_sq_le_sq hsq_le hrem_nn

/- ### Section 4: Power series bridge and three-way root splitting (with unit-circle cancellation) -/

private noncomputable def toCPS (F : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => iteratedDeriv n F 0 / (n.factorial : ℂ)

private lemma toCPS_congr {F G : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (h : Set.EqOn F G (Metric.ball 0 R)) : toCPS F = toCPS G := by
  ext n
  simp only [toCPS, PowerSeries.coeff_mk]
  rw [h.iteratedDeriv_of_isOpen Metric.isOpen_ball n (by simp [hR])]

private lemma toCPS_const (c : ℂ) : toCPS (fun _ => c) = PowerSeries.C c := by
  ext n
  simp only [toCPS, PowerSeries.coeff_mk, iteratedDeriv_const, PowerSeries.coeff_C]
  split_ifs with h
  · subst h; simp
  · simp

private lemma toCPS_id : toCPS (fun z : ℂ => z) = PowerSeries.X := by
  ext n
  simp only [toCPS, PowerSeries.coeff_mk, iteratedDeriv_fun_id_zero, PowerSeries.coeff_X]
  split_ifs with h
  · subst h; simp
  · simp

private lemma toCPS_add {F G : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hF : DifferentiableOn ℂ F (Metric.ball 0 R))
    (hG : DifferentiableOn ℂ G (Metric.ball 0 R)) :
    toCPS (fun z => F z + G z) = toCPS F + toCPS G := by
  have h0 : (0 : ℂ) ∈ Metric.ball 0 R := by simp [hR]
  ext n
  simp only [toCPS, PowerSeries.coeff_mk, map_add]
  have hFc : ContDiffAt ℂ n F 0 :=
    (hF.contDiffOn Metric.isOpen_ball).contDiffAt (Metric.isOpen_ball.mem_nhds h0)
  have hGc : ContDiffAt ℂ n G 0 :=
    (hG.contDiffOn Metric.isOpen_ball).contDiffAt (Metric.isOpen_ball.mem_nhds h0)
  change iteratedDeriv n (F + G) 0 / (n.factorial : ℂ) = _
  rw [iteratedDeriv_add hFc hGc, add_div]

private lemma toCPS_mul {F G : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hF : DifferentiableOn ℂ F (Metric.ball 0 R))
    (hG : DifferentiableOn ℂ G (Metric.ball 0 R)) :
    toCPS (fun z => F z * G z) = toCPS F * toCPS G := by
  have h0 : (0 : ℂ) ∈ Metric.ball 0 R := by simp [hR]
  ext n
  simp only [toCPS, PowerSeries.coeff_mul, PowerSeries.coeff_mk]
  have hFc : ContDiffAt ℂ n F 0 :=
    (hF.contDiffOn Metric.isOpen_ball).contDiffAt (Metric.isOpen_ball.mem_nhds h0)
  have hGc : ContDiffAt ℂ n G 0 :=
    (hG.contDiffOn Metric.isOpen_ball).contDiffAt (Metric.isOpen_ball.mem_nhds h0)
  change iteratedDeriv n (F * G) 0 / (n.factorial : ℂ) = _
  rw [iteratedDeriv_mul hFc hGc, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    (iteratedDeriv i F 0 / (i.factorial : ℂ)) * (iteratedDeriv j G 0 / (j.factorial : ℂ)))]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hchoose : ((n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ)) =
      (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hni : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hi0 : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hni0 : ((n - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  field_simp [hni, hi0, hni0]
  rw [← hchoose]; ring

private lemma toCPS_eval_poly (p : ℂ[X]) :
    toCPS (fun z => p.eval z) = (p : PowerSeries ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, Polynomial.coe_add]
    rw [toCPS_add zero_lt_one p.differentiable.differentiableOn q.differentiable.differentiableOn,
      hp, hq]
  | monomial n a =>
    induction n with
    | zero =>
      simp only [Polynomial.monomial_zero_left, Polynomial.eval_C, Polynomial.coe_C]
      exact toCPS_const a
    | succ n ih =>
      have hmon : Polynomial.monomial (n + 1) a = Polynomial.monomial n a * X := by
        rw [Polynomial.monomial_mul_X]
      rw [hmon, Polynomial.coe_mul, Polynomial.coe_X]
      simp only [Polynomial.eval_mul, Polynomial.eval_X]
      have hdiff_id : DifferentiableOn ℂ (fun z : ℂ => z) (Metric.ball 0 1) :=
        differentiable_id.differentiableOn
      rw [toCPS_mul zero_lt_one (Polynomial.monomial n a).differentiable.differentiableOn hdiff_id,
        ih, toCPS_id]

private lemma reverse_X_sub_C (α : ℂ) : (X - C α).reverse = 1 - C α * X := by
  have h : X - C α = X + C (-α) := by rw [map_neg, sub_eq_add_neg]
  rw [h, Polynomial.reverse_add_C]
  have hXr : (X : ℂ[X]).reverse = 1 := by
    have := Polynomial.reverse_X_mul (1 : ℂ[X])
    rw [mul_one, ← Polynomial.C_1, Polynomial.reverse_C, Polynomial.C_1] at this
    exact this
  rw [hXr, Polynomial.natDegree_X, pow_one, map_neg]; ring

private lemma reverse_prod_X_sub_C (s : Multiset ℂ) :
    ((s.map (fun α : ℂ => X - C α)).prod).reverse =
      (s.map (fun α : ℂ => 1 - C α * X)).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero]
    rw [← Polynomial.C_1, Polynomial.reverse_C]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      Polynomial.reverse_mul_of_domain, reverse_X_sub_C, ih]

private lemma map_reverse_int (f : ℤ[X]) :
    f.reverse.map (algebraMap ℤ ℂ) = (f.map (algebraMap ℤ ℂ)).reverse := by
  have hdeg : (f.map (algebraMap ℤ ℂ)).natDegree = f.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective f
  ext n
  rw [Polynomial.coeff_map, Polynomial.coeff_reverse, Polynomial.coeff_reverse, hdeg,
    Polynomial.coeff_map]

private lemma eval_prod_X_sub_C_conj {T : Multiset ℂ}
    (hT : T.map (starRingEnd ℂ) = T) (z : ℂ) :
    ((T.map (fun α : ℂ => X - C α)).prod).eval (starRingEnd ℂ z) =
      starRingEnd ℂ (((T.map (fun α : ℂ => X - C α)).prod).eval z) := by
  rw [Polynomial.eval_multiset_prod, Polynomial.eval_multiset_prod, map_multiset_prod,
    Multiset.map_map, Multiset.map_map, Multiset.map_map]
  conv_lhs => rw [← hT]
  rw [Multiset.map_map]
  congr 1; ext α; simp

private lemma eval_prod_one_sub_C_mul_X_conj {T : Multiset ℂ}
    (hT : T.map (starRingEnd ℂ) = T) (z : ℂ) :
    ((T.map (fun α : ℂ => 1 - C α * X)).prod).eval (starRingEnd ℂ z) =
      starRingEnd ℂ (((T.map (fun α : ℂ => 1 - C α * X)).prod).eval z) := by
  rw [Polynomial.eval_multiset_prod, Polynomial.eval_multiset_prod, map_multiset_prod,
    Multiset.map_map, Multiset.map_map, Multiset.map_map]
  conv_lhs => rw [← hT]
  rw [Multiset.map_map]
  congr 1; ext α; simp

private lemma multiset_prod_C (s : Multiset ℂ) : (s.map C).prod = C s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

/-- Key self-reciprocity identity for the unit-circle root factor `f₀`:
`f₀^*(X) = C (f₀(0)) * f₀(X)` whenever `S₀` consists of unit-norm roots closed under conjugation. -/
private lemma unit_circle_factor_self_reciprocal {S₀ : Multiset ℂ}
    (hS₀_conj : S₀.map (starRingEnd ℂ) = S₀) (hS₀_norm : ∀ r ∈ S₀, ‖r‖ = 1) :
    (S₀.map (fun r : ℂ => 1 - C r * X)).prod =
      C (((S₀.map (fun r : ℂ => X - C r)).prod).eval 0) *
        (S₀.map (fun r : ℂ => X - C r)).prod := by
  have h1 : (S₀.map (fun r : ℂ => 1 - C r * X)).prod =
      (S₀.map (fun r : ℂ => C (-starRingEnd ℂ r) * (X - C r))).prod := by
    conv_lhs => rw [← hS₀_conj]
    rw [Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun r hr => ?_
    have hrr : starRingEnd ℂ r * r = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hS₀_norm r hr]; norm_num
    have hC1 : C (starRingEnd ℂ r) * C r = 1 := by rw [← map_mul, hrr, map_one]
    simp only [Function.comp_apply, map_neg]
    linear_combination -hC1
  rw [h1, Multiset.prod_map_mul]
  congr 1
  rw [Polynomial.eval_multiset_prod, Multiset.map_map]
  have hCprod : (S₀.map (fun r : ℂ => C (-starRingEnd ℂ r))).prod =
      C ((S₀.map (fun r : ℂ => -starRingEnd ℂ r)).prod) := by
    rw [← multiset_prod_C, Multiset.map_map]; rfl
  rw [hCprod]
  congr 1
  have hneg : S₀.map (fun r : ℂ => -starRingEnd ℂ r) = S₀.map (fun r : ℂ => -r) := by
    conv_rhs => rw [← hS₀_conj]
    rw [Multiset.map_map]
    rfl
  rw [hneg]
  congr 1; ext r; simp

private lemma norm_sq_blaschke_identity (α z : ℂ) :
    ‖1 - starRingEnd ℂ α * z‖ ^ 2 - ‖z - α‖ ^ 2 = (1 - ‖α‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, mul_re, mul_im,
    Complex.conj_re, Complex.conj_im, one_re, one_im]
  ring

private lemma prod_blaschke_eq_on_circle {T : Multiset ℂ} (hTc : T.map (starRingEnd ℂ) = T)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖((T.map (fun r : ℂ => X - C r)).prod).eval z‖ =
      ‖((T.map (fun r : ℂ => 1 - C r * X)).prod).eval z‖ := by
  have h1 : ‖((T.map (fun r : ℂ => X - C r)).prod).eval z‖ =
      (T.map (fun r : ℂ => ‖z - r‖)).prod := by
    rw [Polynomial.eval_multiset_prod, multiset_norm_prod, Multiset.map_map, Multiset.map_map]
    congr 1; ext r; simp
  have h2 : ‖((T.map (fun r : ℂ => 1 - C r * X)).prod).eval z‖ =
      (T.map (fun r : ℂ => ‖1 - starRingEnd ℂ r * z‖)).prod := by
    rw [Polynomial.eval_multiset_prod, multiset_norm_prod, Multiset.map_map, Multiset.map_map]
    conv_lhs => rw [← hTc]
    rw [Multiset.map_map]
    congr 1; ext r; simp
  rw [h1, h2]
  congr 1
  refine Multiset.map_congr rfl fun r _ => ?_
  have hsq := norm_sq_blaschke_identity r z
  rw [hz] at hsq
  nlinarith only [hsq, norm_nonneg (z - r), norm_nonneg (1 - starRingEnd ℂ r * z)]

private lemma exists_radius_avoiding_roots (Sm Sp : Multiset ℂ)
    (hSm : ∀ α ∈ Sm, ‖α‖ < 1) (hSp : ∀ α ∈ Sp, 1 < ‖α‖) :
    ∃ R : ℝ, 1 < R ∧ (∀ α ∈ Sm, ‖α‖ * R < 1) ∧ (∀ α ∈ Sp, R < ‖α‖) := by
  have h1 : ∃ R₁ : ℝ, 1 < R₁ ∧ ∀ α ∈ Sm, ‖α‖ * R₁ < 1 := by
    induction Sm using Multiset.induction_on with
    | empty => exact ⟨2, by norm_num, by simp⟩
    | cons a s ih =>
      obtain ⟨R₁, hR₁, hR₁s⟩ := ih (fun α hα => hSm α (Multiset.mem_cons_of_mem hα))
      have ha : ‖a‖ < 1 := hSm a (Multiset.mem_cons_self a s)
      by_cases ha0 : ‖a‖ = 0
      · refine ⟨R₁, hR₁, fun α hα => ?_⟩
        rcases Multiset.mem_cons.mp hα with rfl | hs
        · rw [ha0, zero_mul]; norm_num
        · exact hR₁s α hs
      · have hapos : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg a) (Ne.symm ha0)
        set R' := min R₁ ((1 + 1 / ‖a‖) / 2)
        have h1lt : 1 < (1 + 1 / ‖a‖) / 2 := by
          have : 1 < 1 / ‖a‖ := (one_lt_div hapos).mpr ha
          linarith
        refine ⟨R', lt_min hR₁ h1lt, fun α hα => ?_⟩
        rcases Multiset.mem_cons.mp hα with rfl | hs
        · have hle : R' ≤ (1 + 1 / ‖α‖) / 2 := min_le_right _ _
          have hne : ‖α‖ ≠ 0 := hapos.ne'
          have hmul : ‖α‖ * ((1 + 1 / ‖α‖) / 2) = (‖α‖ + 1) / 2 := by field_simp [hne]
          have hstep : ‖α‖ * R' ≤ ‖α‖ * ((1 + 1 / ‖α‖) / 2) :=
            mul_le_mul_of_nonneg_left hle hapos.le
          linarith
        · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_left _ _) (norm_nonneg α))
            (hR₁s α hs)
  have h2 : ∃ R₂ : ℝ, 1 < R₂ ∧ ∀ α ∈ Sp, R₂ < ‖α‖ := by
    induction Sp using Multiset.induction_on with
    | empty => exact ⟨2, by norm_num, by simp⟩
    | cons a s ih =>
      obtain ⟨R₂, hR₂, hR₂s⟩ := ih (fun α hα => hSp α (Multiset.mem_cons_of_mem hα))
      have ha : 1 < ‖a‖ := hSp a (Multiset.mem_cons_self a s)
      refine ⟨min R₂ ((1 + ‖a‖) / 2), lt_min hR₂ (by linarith), fun α hα => ?_⟩
      rcases Multiset.mem_cons.mp hα with rfl | hs
      · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
      · exact lt_of_le_of_lt (min_le_left _ _) (hR₂s α hs)
  obtain ⟨R₁, hR₁, hSmR⟩ := h1
  obtain ⟨R₂, hR₂, hSpR⟩ := h2
  refine ⟨min R₁ R₂, lt_min hR₁ hR₂, ?_, ?_⟩
  · intro α hα
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_left _ _) (norm_nonneg α)) (hSmR α hα)
  · intro α hα
    exact lt_of_le_of_lt (min_le_right _ _) (hSpR α hα)

private lemma norm_ofReal_eq_one_of_sq_eq_one {x : ℝ} (hx : x ^ 2 = 1) : ‖(x : ℂ)‖ = 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  nlinarith [abs_nonneg x, sq_abs x]

/- ### Section 5: Even-coefficient power series and proof of the odd-coefficient bound -/

private lemma odd_poly_diff_even_coeffs {f : ℤ[X]}
    (hc0 : f.coeff 0 = 1 ∨ f.coeff 0 = -1)
    (hodd : LehmerMahlerMeasureProblem.Polynomial.HasOddCoeffs f) (j : ℕ) :
    Even ((C (f.coeff 0) * f - f.reverse).coeff j) := by
  by_cases hj : j ≤ f.natDegree
  · have hfj : Odd (f.coeff j) := hodd j hj
    have hrevj : Odd (f.reverse.coeff j) := by
      rw [Polynomial.coeff_reverse, Polynomial.revAt_le hj]
      exact hodd (f.natDegree - j) (Nat.sub_le _ _)
    have hcfj : Odd ((C (f.coeff 0) * f).coeff j) := by
      rw [Polynomial.coeff_C_mul]
      rcases hc0 with h1 | hm1
      · rw [h1, one_mul]; exact hfj
      · rw [hm1, neg_one_mul]; exact hfj.neg
    rw [Polynomial.coeff_sub]
    exact hcfj.sub_odd hrevj
  · push Not at hj
    have h1 : f.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hj
    have h2 : f.reverse.coeff j = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt f.reverse_natDegree_le hj)
    have hzero : (C (f.coeff 0) * f - f.reverse).coeff j = 0 := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, h1, h2]; ring
    rw [hzero]
    exact Even.zero

private lemma even_coeff_mul_of_left_even {D Q : PowerSeries ℤ}
    (hD : ∀ j, Even (PowerSeries.coeff j D)) (n : ℕ) :
    Even (PowerSeries.coeff n (D * Q)) := by
  rw [PowerSeries.coeff_mul]
  refine Finset.even_sum _ fun p _ => (hD p.1).mul_right _

private lemma odd_reduced {f : ℤ[X]} (hmon : f.Monic)
    (hc0 : f.coeff 0 = 1 ∨ f.coeff 0 = -1)
    (hM : 1 < LehmerMahlerMeasureProblem.mahlerMeasureZ f)
    (hf' : f.reverse ≠ f) (hf'' : f.reverse ≠ -f)
    (hodd : LehmerMahlerMeasureProblem.Polynomial.HasOddCoeffs f) :
    (1 / LehmerMahlerMeasureProblem.mahlerMeasureZ f) ^ 2 +
      (1 / LehmerMahlerMeasureProblem.mahlerMeasureZ f) ≤ 1 := by
  set M : ℝ := LehmerMahlerMeasureProblem.mahlerMeasureZ f
  set d : ℝ := 1 / M
  have hd_pos : 0 < d := by positivity
  have hd_lt1 : d < 1 := (div_lt_one (by linarith : 0 < M)).mpr hM
  have hdM : d * M = 1 := one_div_mul_cancel (by linarith : M ≠ 0)
  set fc : ℂ[X] := f.map (algebraMap ℤ ℂ)
  set S : Multiset ℂ := fc.roots
  have hfc_monic : fc.Monic := hmon.map (algebraMap ℤ ℂ)
  have hfc_splits : fc.Splits := IsAlgClosed.splits fc
  have hfc_eq : fc = (S.map (fun r : ℂ => X - C r)).prod :=
    hfc_splits.eq_prod_roots_of_monic hfc_monic
  have hfc_conj : fc.map (starRingEnd ℂ) = fc := by
    ext n; simp [fc, Polynomial.coeff_map]
  have hS_conj : S.map (starRingEnd ℂ) = S := by
    have hcard : S.card = fc.natDegree := hfc_splits.natDegree_eq_card_roots.symm
    have h := Polynomial.roots_map_of_injective_of_card_eq_natDegree (starRingEnd ℂ).injective hcard
    rw [hfc_conj] at h
    exact h
  -- Three-way split of roots: Sm (‖r‖ < 1), S₀ (‖r‖ = 1), Sp (1 < ‖r‖)
  set Sm : Multiset ℂ := S.filter (fun r : ℂ => ‖r‖ < 1)
  set S₀ : Multiset ℂ := S.filter (fun r : ℂ => ‖r‖ = 1)
  set Sp : Multiset ℂ := S.filter (fun r : ℂ => 1 < ‖r‖)
  have hS_split : S = Sm + (S₀ + Sp) := by
    have h1 := (Multiset.filter_add_not (fun r : ℂ => ‖r‖ < 1) S).symm
    have h2 := (Multiset.filter_add_not (fun r : ℂ => ‖r‖ = 1)
      (S.filter (fun r : ℂ => ¬ ‖r‖ < 1))).symm
    have hS0 : (S.filter (fun r : ℂ => ¬ ‖r‖ < 1)).filter (fun r : ℂ => ‖r‖ = 1) = S₀ := by
      rw [Multiset.filter_filter]
      refine Multiset.filter_congr fun r _ => ?_
      constructor
      · intro h; exact h.1
      · intro h; exact ⟨h, by rw [h]; exact lt_irrefl 1⟩
    have hSp : (S.filter (fun r : ℂ => ¬ ‖r‖ < 1)).filter (fun r : ℂ => ¬ ‖r‖ = 1) = Sp := by
      rw [Multiset.filter_filter]
      refine Multiset.filter_congr fun r _ => ?_
      constructor
      · intro h; exact lt_of_le_of_ne (not_lt.mp h.2) (Ne.symm h.1)
      · intro h; exact ⟨h.ne', not_lt.mpr h.le⟩
    rw [hS0, hSp] at h2
    rw [← h2]
    exact h1
  have hSm_conj : Sm.map (starRingEnd ℂ) = Sm := by
    unfold Sm; conv_rhs => rw [← hS_conj]
    rw [Multiset.filter_map]; congr 1
    refine Multiset.filter_congr fun r _ => by simp
  have hS0_conj : S₀.map (starRingEnd ℂ) = S₀ := by
    unfold S₀; conv_rhs => rw [← hS_conj]
    rw [Multiset.filter_map]; congr 1
    refine Multiset.filter_congr fun r _ => by simp
  have hSp_conj : Sp.map (starRingEnd ℂ) = Sp := by
    unfold Sp; conv_rhs => rw [← hS_conj]
    rw [Multiset.filter_map]; congr 1
    refine Multiset.filter_congr fun r _ => by simp
  set fm : ℂ[X] := (Sm.map (fun r : ℂ => X - C r)).prod
  set f₀ : ℂ[X] := (S₀.map (fun r : ℂ => X - C r)).prod
  set fp : ℂ[X] := (Sp.map (fun r : ℂ => X - C r)).prod
  set fms : ℂ[X] := (Sm.map (fun r : ℂ => 1 - C r * X)).prod
  set f₀s : ℂ[X] := (S₀.map (fun r : ℂ => 1 - C r * X)).prod
  set fps : ℂ[X] := (Sp.map (fun r : ℂ => 1 - C r * X)).prod
  have hfc_prod : fc = fm * (f₀ * fp) := by
    rw [hfc_eq, hS_split, Multiset.map_add, Multiset.prod_add, Multiset.map_add, Multiset.prod_add]
  have hfrc_prod : f.reverse.map (algebraMap ℤ ℂ) = fms * (f₀s * fps) := by
    rw [map_reverse_int f]
    change fc.reverse = fms * (f₀s * fps)
    rw [hfc_eq, reverse_prod_X_sub_C, hS_split, Multiset.map_add, Multiset.prod_add,
      Multiset.map_add, Multiset.prod_add]
  have hf0_self : f₀s = C (f₀.eval 0) * f₀ :=
    unit_circle_factor_self_reciprocal hS0_conj (fun r hr => (Multiset.mem_filter.mp hr).2)
  have hf0_0_norm : ‖f₀.eval 0‖ = 1 := by
    rw [Polynomial.eval_multiset_prod, multiset_norm_prod, Multiset.map_map, Multiset.map_map]
    refine Multiset.prod_eq_one fun x hx => ?_
    rw [Multiset.mem_map] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    simp [(Multiset.mem_filter.mp hr).2]
  have hf0_0_im : (f₀.eval 0).im = 0 := by
    have h := congr_arg Complex.im (eval_prod_X_sub_C_conj hS0_conj 0)
    simp only [map_zero, Complex.conj_im] at h
    linarith only [h]
  set ε₀ : ℝ := (f₀.eval 0).re
  have hf0_0_val : f₀.eval 0 = (ε₀ : ℂ) := by
    apply Complex.ext
    · simp [ε₀]
    · simp [hf0_0_im]
  have hε0_sq : ε₀ ^ 2 = 1 := by
    have h : ‖(ε₀ : ℂ)‖ = 1 := by rw [← hf0_0_val]; exact hf0_0_norm
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    nlinarith only [h, sq_abs ε₀]
  have hfms_0 : fms.eval 0 = 1 := by
    rw [Polynomial.eval_multiset_prod]
    refine Multiset.prod_eq_one fun x hx => ?_
    rw [Multiset.mem_map] at hx; obtain ⟨p, hp, rfl⟩ := hx
    rw [Multiset.mem_map] at hp; obtain ⟨r, _, rfl⟩ := hp; simp
  have hfps_0 : fps.eval 0 = 1 := by
    rw [Polynomial.eval_multiset_prod]
    refine Multiset.prod_eq_one fun x hx => ?_
    rw [Multiset.mem_map] at hx; obtain ⟨p, hp, rfl⟩ := hx
    rw [Multiset.mem_map] at hp; obtain ⟨r, _, rfl⟩ := hp; simp
  have hfp_0_norm : ‖fp.eval 0‖ = M := by
    have hM_eq : M = (S.map (fun r : ℂ => max 1 ‖r‖)).prod := by
      change ‖fc.leadingCoeff‖ * (S.map (fun r : ℂ => max 1 ‖r‖)).prod = _
      rw [hfc_monic.leadingCoeff, norm_one, one_mul]
    rw [hM_eq, hS_split, Multiset.map_add, Multiset.prod_add, Multiset.map_add, Multiset.prod_add]
    have hSm_one : (Sm.map (fun r : ℂ => max 1 ‖r‖)).prod = 1 := by
      refine Multiset.prod_eq_one fun x hx => ?_
      rw [Multiset.mem_map] at hx; obtain ⟨r, hr, rfl⟩ := hx
      exact max_eq_left (Multiset.mem_filter.mp hr).2.le
    have hS0_one : (S₀.map (fun r : ℂ => max 1 ‖r‖)).prod = 1 := by
      refine Multiset.prod_eq_one fun x hx => ?_
      rw [Multiset.mem_map] at hx; obtain ⟨r, hr, rfl⟩ := hx
      rw [(Multiset.mem_filter.mp hr).2]; exact max_self 1
    have hSp_eq : Sp.map (fun r : ℂ => max 1 ‖r‖) = Sp.map (fun r : ℂ => ‖r‖) := by
      refine Multiset.map_congr rfl fun r hr => max_eq_right (Multiset.mem_filter.mp hr).2.le
    rw [hSm_one, hS0_one, one_mul, one_mul, hSp_eq]
    rw [Polynomial.eval_multiset_prod, multiset_norm_prod, Multiset.map_map, Multiset.map_map]
    congr 1; ext r; simp
  have hfp_0_im : (fp.eval 0).im = 0 := by
    have h := congr_arg Complex.im (eval_prod_X_sub_C_conj hSp_conj 0)
    simp only [map_zero, Complex.conj_im] at h
    linarith only [h]
  set εp : ℝ := if 0 ≤ (fp.eval 0).re then 1 else -1
  have hεp_sq : εp ^ 2 = 1 := by simp only [εp]; split_ifs <;> norm_num
  have hfp_0_val : fp.eval 0 = ((εp * M : ℝ) : ℂ) := by
    have hnorm : |(fp.eval 0).re| = M := by
      have hre_eq : fp.eval 0 = (((fp.eval 0).re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [hfp_0_im]
      have h1 : ‖fp.eval 0‖ = |(fp.eval 0).re| := by
        conv_lhs => rw [hre_eq]; rw [Complex.norm_real, Real.norm_eq_abs]
      linarith only [h1, hfp_0_norm]
    apply Complex.ext
    · simp only [Complex.ofReal_re, εp]
      split_ifs with hge
      · rw [one_mul, ← hnorm, abs_of_nonneg hge]
      · rw [neg_one_mul, ← hnorm, abs_of_neg (not_le.mp hge), neg_neg]
    · simp [hfp_0_im]
  set ε : ℝ := (f.coeff 0 : ℝ)
  have hε_sq : ε ^ 2 = 1 := by rcases hc0 with h | h <;> simp [ε, h]
  set εm : ℝ := ε * ε₀ * εp
  have hεm_sq : εm ^ 2 = 1 := by
    simp only [εm]
    linear_combination (ε₀ ^ 2 * εp ^ 2) * hε_sq + εp ^ 2 * hε0_sq + hεp_sq
  have hε0_εm : ε₀ * εm = ε * εp := by
    simp only [εm]; linear_combination (ε * εp) * hε0_sq
  have hfm_0_val : fm.eval 0 = ((εm * d : ℝ) : ℂ) := by
    have hprod0 : fm.eval 0 * (f₀.eval 0 * fp.eval 0) = (ε : ℂ) := by
      have h1 := congr_arg (Polynomial.eval 0) hfc_prod
      rw [Polynomial.eval_mul, Polynomial.eval_mul, ← Polynomial.coeff_zero_eq_eval_zero,
        Polynomial.coeff_map] at h1
      simpa [ε] using h1.symm
    rw [hf0_0_val, hfp_0_val] at hprod0
    have hne : (ε₀ : ℂ) * ((εp * M : ℝ) : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_mul]
      intro h0
      have h0' : ε₀ * (εp * M) = 0 := Complex.ofReal_eq_zero.mp h0
      have hM0 : M = 0 := by
        linear_combination (ε₀ * εp) * h0' - (εp ^ 2 * M) * hε0_sq - M * hεp_sq
      linarith only [hM, hM0]
    apply mul_right_cancel₀ hne
    rw [hprod0]
    push_cast
    have h1 : εm * d * (ε₀ * (εp * M)) = ε := by
      have h2 : εm * ε₀ * εp = ε := by
        linear_combination εp * hε0_εm + ε * hεp_sq
      calc εm * d * (ε₀ * (εp * M)) = (εm * ε₀ * εp) * (d * M) := by ring
        _ = ε * 1 := by rw [h2, hdM]
        _ = ε := mul_one _
    exact_mod_cast h1.symm
  -- Radius R₀ > 1 avoiding roots of fms and fp
  obtain ⟨R₀, hR₀_gt1, hSmR₀, hSpR₀⟩ := exists_radius_avoiding_roots Sm Sp
    (fun r hr => (Multiset.mem_filter.mp hr).2) (fun r hr => (Multiset.mem_filter.mp hr).2)
  have hfms_ne : ∀ z ∈ Metric.ball (0 : ℂ) R₀, fms.eval z ≠ 0 := by
    intro z hz
    simp only [Metric.mem_ball, dist_zero_right] at hz
    rw [Polynomial.eval_multiset_prod]
    intro h0
    rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at h0
    obtain ⟨p, hp, hp0⟩ := h0
    rw [Multiset.mem_map] at hp; obtain ⟨r, hr, rfl⟩ := hp
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X] at hp0
    have hrz : ‖r * z‖ = 1 := by rw [(sub_eq_zero.mp hp0).symm, norm_one]
    rw [norm_mul] at hrz
    have hlt : ‖r‖ * ‖z‖ < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hz.le (norm_nonneg r)) (hSmR₀ r hr)
    linarith only [hrz, hlt]
  have hfp_ne : ∀ z ∈ Metric.ball (0 : ℂ) R₀, fp.eval z ≠ 0 := by
    intro z hz
    simp only [Metric.mem_ball, dist_zero_right] at hz
    rw [Polynomial.eval_multiset_prod]
    intro h0
    rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at h0
    obtain ⟨p, hp, hp0⟩ := h0
    rw [Multiset.mem_map] at hp; obtain ⟨r, hr, rfl⟩ := hp
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hp0
    have hzr : z = r := sub_eq_zero.mp hp0
    rw [hzr] at hz
    linarith only [hz, hSpR₀ r hr]
  set g : ℂ → ℂ := fun z => (εm : ℂ) * fm.eval z / fms.eval z
  set h : ℂ → ℂ := fun z => (εp : ℂ) * fps.eval z / fp.eval z
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 R₀) := fun z hz =>
    (((differentiableAt_const _).mul fm.differentiableAt).div
      fms.differentiableAt (hfms_ne z hz)).differentiableWithinAt
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 R₀) := fun z hz =>
    (((differentiableAt_const _).mul fps.differentiableAt).div
      fp.differentiableAt (hfp_ne z hz)).differentiableWithinAt
  have hfm_conj : ∀ z, fm.eval (starRingEnd ℂ z) = starRingEnd ℂ (fm.eval z) :=
    eval_prod_X_sub_C_conj hSm_conj
  have hfms_conj : ∀ z, fms.eval (starRingEnd ℂ z) = starRingEnd ℂ (fms.eval z) :=
    eval_prod_one_sub_C_mul_X_conj hSm_conj
  have hfp_conj : ∀ z, fp.eval (starRingEnd ℂ z) = starRingEnd ℂ (fp.eval z) :=
    eval_prod_X_sub_C_conj hSp_conj
  have hfps_conj : ∀ z, fps.eval (starRingEnd ℂ z) = starRingEnd ℂ (fps.eval z) :=
    eval_prod_one_sub_C_mul_X_conj hSp_conj
  have hg_conj : ∀ z, g (starRingEnd ℂ z) = starRingEnd ℂ (g z) := fun z => by
    simp only [g, map_div₀, map_mul, Complex.conj_ofReal, hfm_conj, hfms_conj]
  have hh_conj : ∀ z, h (starRingEnd ℂ z) = starRingEnd ℂ (h z) := fun z => by
    simp only [h, map_div₀, map_mul, Complex.conj_ofReal, hfps_conj, hfp_conj]
  have hεm_norm : ‖(εm : ℂ)‖ = 1 := norm_ofReal_eq_one_of_sq_eq_one hεm_sq
  have hεp_norm : ‖(εp : ℂ)‖ = 1 := norm_ofReal_eq_one_of_sq_eq_one hεp_sq
  have hg_eq1 : ∀ z : ℂ, ‖z‖ = 1 → ‖g z‖ = 1 := by
    intro z hz
    have hzR : z ∈ Metric.ball (0 : ℂ) R₀ := by
      simp only [Metric.mem_ball, dist_zero_right]; linarith only [hz, hR₀_gt1]
    have hne : ‖fms.eval z‖ ≠ 0 := norm_ne_zero_iff.mpr (hfms_ne z hzR)
    simp only [g, norm_div, norm_mul, hεm_norm, one_mul]
    rw [prod_blaschke_eq_on_circle hSm_conj hz, div_self hne]
  have hh_eq1 : ∀ z : ℂ, ‖z‖ = 1 → ‖h z‖ = 1 := by
    intro z hz
    have hzR : z ∈ Metric.ball (0 : ℂ) R₀ := by
      simp only [Metric.mem_ball, dist_zero_right]; linarith only [hz, hR₀_gt1]
    have hne : ‖fp.eval z‖ ≠ 0 := norm_ne_zero_iff.mpr (hfp_ne z hzR)
    simp only [h, norm_div, norm_mul, hεp_norm, one_mul]
    rw [← prod_blaschke_eq_on_circle hSp_conj hz, div_self hne]
  obtain ⟨ha_cast, ha_orth⟩ := taylor_orthogonality_of_unit_circle hR₀_gt1
    hg_diff (fun z _ => hg_conj z) hg_eq1
  obtain ⟨hb_cast, hb_orth⟩ := taylor_orthogonality_of_unit_circle hR₀_gt1
    hh_diff (fun z _ => hh_conj z) hh_eq1
  set a : ℕ → ℝ := fun n => (iteratedDeriv n g 0 / (n.factorial : ℂ)).re
  set b : ℕ → ℝ := fun n => (iteratedDeriv n h 0 / (n.factorial : ℂ)).re
  have hg0 : g 0 = (d : ℂ) := by
    simp only [g, hfm_0_val, hfms_0, div_one]
    push_cast
    exact_mod_cast (by linear_combination d * hεm_sq : εm * (εm * d) = d)
  have hh0 : h 0 = (d : ℂ) := by
    simp only [h, hfps_0, mul_one, hfp_0_val]
    have hne : ((εp * M : ℝ) : ℂ) ≠ 0 := by
      intro h0
      have h0' : εp * M = 0 := Complex.ofReal_eq_zero.mp h0
      have hM0 : M = 0 := by linear_combination εp * h0' - M * hεp_sq
      linarith only [hM, hM0]
    rw [div_eq_iff hne]
    push_cast
    exact_mod_cast (by linear_combination -εp * hdM : εp = d * (εp * M))
  have ha0 : a 0 = d := by
    simp only [a, iteratedDeriv_zero, hg0, Nat.factorial_zero, Nat.cast_one, div_one,
      Complex.ofReal_re]
  have hb0 : b 0 = d := by
    simp only [b, iteratedDeriv_zero, hh0, Nat.factorial_zero, Nat.cast_one, div_one,
      Complex.ofReal_re]
  -- Construct C_ps = C (f.coeff 0) * f * inv_fr ∈ PowerSeries ℤ
  have hfr_cc : PowerSeries.constantCoeff (f.reverse : PowerSeries ℤ) = 1 := by
    rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_reverse, hmon.leadingCoeff]
  set inv_fr : PowerSeries ℤ := PowerSeries.invOfUnit (f.reverse : PowerSeries ℤ) (1 : ℤˣ)
  have hfr_mul_inv : (f.reverse : PowerSeries ℤ) * inv_fr = 1 :=
    PowerSeries.mul_invOfUnit _ (1 : ℤˣ) (by simpa using hfr_cc)
  set C_ps : PowerSeries ℤ := PowerSeries.C (f.coeff 0) * (f : PowerSeries ℤ) * inv_fr
  have hC_cc : PowerSeries.constantCoeff C_ps = 1 := by
    simp only [C_ps, inv_fr, map_mul, PowerSeries.constantCoeff_C, Polynomial.constantCoeff_coe,
      PowerSeries.constantCoeff_invOfUnit, Units.val_one, inv_one, mul_one]
    rcases hc0 with h1 | hm1
    · simp [h1]
    · simp [hm1]
  have hC_ne1 : C_ps ≠ 1 := by
    intro h1
    have hmul : (f.reverse : PowerSeries ℤ) = PowerSeries.C (f.coeff 0) * (f : PowerSeries ℤ) := by
      calc (f.reverse : PowerSeries ℤ) = (f.reverse : PowerSeries ℤ) * 1 := (mul_one _).symm
        _ = (f.reverse : PowerSeries ℤ) * C_ps := by rw [h1]
        _ = PowerSeries.C (f.coeff 0) * (f : PowerSeries ℤ) *
            ((f.reverse : PowerSeries ℤ) * inv_fr) := by simp only [C_ps]; ring
        _ = PowerSeries.C (f.coeff 0) * (f : PowerSeries ℤ) := by rw [hfr_mul_inv, mul_one]
    have hpoly : f.reverse = C (f.coeff 0) * f := by
      apply Polynomial.ext; intro n
      have hcn := congr_arg (PowerSeries.coeff n) hmul
      rw [Polynomial.coeff_coe, PowerSeries.coeff_C_mul, Polynomial.coeff_coe] at hcn
      rw [Polynomial.coeff_C_mul]; exact hcn
    rcases hc0 with h1' | hm1'
    · rw [h1', map_one, one_mul] at hpoly; exact hf' hpoly
    · rw [hm1', map_neg, map_one, neg_one_mul] at hpoly; exact hf'' hpoly
  -- Power series identity G = C_ps * H (f₀ cancels on ball 0 R₀!)
  have hR₀_pos : 0 < R₀ := by linarith only [hR₀_gt1]
  have hfg_eqOn : Set.EqOn (fun z => (f.reverse.map (algebraMap ℤ ℂ)).eval z * g z)
      (fun z => ((ε : ℂ) * fc.eval z) * h z) (Metric.ball 0 R₀) := by
    intro z hz
    have hfms0 := hfms_ne z hz
    have hfp0 := hfp_ne z hz
    rw [hfrc_prod, hfc_prod, hf0_self, hf0_0_val]
    simp only [g, h, Polynomial.eval_mul, Polynomial.eval_C]
    have hεeq : (ε₀ : ℂ) * (εm : ℂ) = (ε : ℂ) * (εp : ℂ) := by
      exact_mod_cast hε0_εm
    field_simp [hfms0, hfp0]
    linear_combination fm.eval z * f₀.eval z * fps.eval z * hεeq
  have hps_gh_C : PowerSeries.map (algebraMap ℤ ℂ) (f.reverse : PowerSeries ℤ) * toCPS g =
      PowerSeries.C (ε : ℂ) * PowerSeries.map (algebraMap ℤ ℂ) (f : PowerSeries ℤ) * toCPS h := by
    have h1 := toCPS_congr hR₀_pos hfg_eqOn
    have hdiff_fr : DifferentiableOn ℂ (fun z => (f.reverse.map (algebraMap ℤ ℂ)).eval z) (Metric.ball 0 R₀) :=
      (f.reverse.map (algebraMap ℤ ℂ)).differentiable.differentiableOn
    have hdiff_fc : DifferentiableOn ℂ (fun z => fc.eval z) (Metric.ball 0 R₀) :=
      fc.differentiable.differentiableOn
    have hdiff_efc : DifferentiableOn ℂ (fun z => (ε : ℂ) * fc.eval z) (Metric.ball 0 R₀) :=
      (differentiableOn_const _).mul hdiff_fc
    rw [toCPS_mul hR₀_pos hdiff_fr hg_diff, toCPS_mul hR₀_pos hdiff_efc hh_diff,
      toCPS_mul hR₀_pos (differentiableOn_const _) hdiff_fc,
      toCPS_const, toCPS_eval_poly, toCPS_eval_poly] at h1
    have hmap_poly : ∀ p : ℤ[X], ((p.map (algebraMap ℤ ℂ) : ℂ[X]) : PowerSeries ℂ) =
        PowerSeries.map (algebraMap ℤ ℂ) (p : PowerSeries ℤ) := by
      intro p; ext n; simp [Polynomial.coeff_coe, PowerSeries.coeff_map]
    simpa [fc, hmap_poly] using h1
  have htoCPS_a : toCPS g = PowerSeries.map (algebraMap ℝ ℂ) (PowerSeries.mk a) := by
    ext n; simp [toCPS, PowerSeries.coeff_map, ha_cast n]
  have htoCPS_b : toCPS h = PowerSeries.map (algebraMap ℝ ℂ) (PowerSeries.mk b) := by
    ext n; simp [toCPS, PowerSeries.coeff_map, hb_cast n]
  have hmap_inj : Function.Injective (PowerSeries.map (algebraMap ℝ ℂ)) := by
    intro x y hxy; ext n
    have hcn := congr_arg (PowerSeries.coeff n) hxy
    simp only [PowerSeries.coeff_map] at hcn
    exact Complex.ofReal_injective hcn
  have hG_eq_CH : PowerSeries.mk a =
      PowerSeries.map (algebraMap ℤ ℝ) C_ps * PowerSeries.mk b := by
    apply hmap_inj
    have hcomp_ZC : PowerSeries.map (algebraMap ℝ ℂ) (PowerSeries.map (algebraMap ℤ ℝ) C_ps) =
        PowerSeries.map (algebraMap ℤ ℂ) C_ps := by ext n; simp [PowerSeries.coeff_map]
    rw [map_mul, hcomp_ZC, ← htoCPS_a, ← htoCPS_b]
    have hmul_inv : PowerSeries.map (algebraMap ℤ ℂ) (f.reverse : PowerSeries ℤ) *
        PowerSeries.map (algebraMap ℤ ℂ) inv_fr = 1 := by
      rw [← map_mul, hfr_mul_inv, map_one]
    have hC_map : PowerSeries.map (algebraMap ℤ ℂ) C_ps =
        PowerSeries.C (ε : ℂ) * PowerSeries.map (algebraMap ℤ ℂ) (f : PowerSeries ℤ) *
          PowerSeries.map (algebraMap ℤ ℂ) inv_fr := by
      simp only [C_ps, map_mul, PowerSeries.map_C, ε]; simp
    calc toCPS g = (PowerSeries.map (algebraMap ℤ ℂ) (f.reverse : PowerSeries ℤ) *
          PowerSeries.map (algebraMap ℤ ℂ) inv_fr) * toCPS g := by rw [hmul_inv, one_mul]
      _ = PowerSeries.map (algebraMap ℤ ℂ) inv_fr *
          (PowerSeries.map (algebraMap ℤ ℂ) (f.reverse : PowerSeries ℤ) * toCPS g) := by ring
      _ = PowerSeries.map (algebraMap ℤ ℂ) inv_fr *
          (PowerSeries.C (ε : ℂ) * PowerSeries.map (algebraMap ℤ ℂ) (f : PowerSeries ℤ) * toCPS h) := by
          rw [hps_gh_C]
      _ = PowerSeries.map (algebraMap ℤ ℂ) C_ps * toCPS h := by rw [hC_map]; ring
  -- Every coefficient of C_ps - 1 is EVEN
  have hC_sub_even : ∀ n, Even (PowerSeries.coeff n (C_ps - 1)) := by
    have hsub_eq : C_ps - 1 = ((C (f.coeff 0) * f - f.reverse : ℤ[X]) : PowerSeries ℤ) * inv_fr := by
      have h1 : ((C (f.coeff 0) * f - f.reverse : ℤ[X]) : PowerSeries ℤ) =
          PowerSeries.C (f.coeff 0) * (f : PowerSeries ℤ) - (f.reverse : PowerSeries ℤ) := by
        ext n
        rw [Polynomial.coeff_coe, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          map_sub, PowerSeries.coeff_C_mul, Polynomial.coeff_coe, Polynomial.coeff_coe]
      rw [h1, sub_mul, hfr_mul_inv]
    rw [hsub_eq]
    refine even_coeff_mul_of_left_even fun j => ?_
    rw [Polynomial.coeff_coe]
    exact odd_poly_diff_even_coeffs hc0 hodd j
  -- Find least k ≥ 1 with PowerSeries.coeff k C_ps ≠ 0
  have hex : ∃ n, 1 ≤ n ∧ PowerSeries.coeff n C_ps ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hC_ne1
    ext n
    rcases n with _ | n
    · simp [PowerSeries.coeff_zero_eq_constantCoeff, hC_cc]
    · rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n)]
      exact hall (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
  classical
  set k := Nat.find hex
  have hk_spec : 1 ≤ k ∧ PowerSeries.coeff k C_ps ≠ 0 := Nat.find_spec hex
  have hC_zero : ∀ j, 1 ≤ j → j < k → PowerSeries.coeff j C_ps = 0 := by
    intro j hj1 hjk; by_contra hne; exact Nat.find_min hex hjk ⟨hj1, hne⟩
  have hck_even : Even (PowerSeries.coeff k C_ps) := by
    have h := hC_sub_even k
    rw [map_sub, PowerSeries.coeff_one, if_neg (by omega : k ≠ 0), sub_zero] at h
    exact h
  have hck_abs_ge2 : (2 : ℝ) ≤ |((PowerSeries.coeff k C_ps : ℤ) : ℝ)| := by
    obtain ⟨t, ht⟩ := hck_even
    have hne := hk_spec.2
    have hZ : (2 : ℤ) ≤ |PowerSeries.coeff k C_ps| := by
      have ht0 : t ≠ 0 := by omega
      have h1 : 1 ≤ |t| := Int.one_le_abs ht0
      have h2 : |PowerSeries.coeff k C_ps| = 2 * |t| := by
        rw [ht, ← two_mul, abs_mul]; norm_num
      omega
    exact_mod_cast hZ
  -- Extract a k - b k = (C_ps.coeff k) * d
  have hak_sub_bk : a k - b k = ((PowerSeries.coeff k C_ps : ℤ) : ℝ) * d := by
    have hck := congr_arg (PowerSeries.coeff k) hG_eq_CH
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        PowerSeries.coeff i (PowerSeries.map (algebraMap ℤ ℝ) C_ps) *
          PowerSeries.coeff j (PowerSeries.mk b)),
      Finset.sum_range_succ] at hck
    have hhead : ∑ i ∈ Finset.range k,
        PowerSeries.coeff i (PowerSeries.map (algebraMap ℤ ℝ) C_ps) *
          PowerSeries.coeff (k - i) (PowerSeries.mk b) = b k := by
      rw [Finset.sum_eq_single 0]
      · simp [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff, hC_cc]
      · intro i hi hi0
        have hi_lt : i < k := Finset.mem_range.mp hi
        rw [PowerSeries.coeff_map, hC_zero i (by omega) hi_lt]; simp
      · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
    rw [hhead, Nat.sub_self, PowerSeries.coeff_mk, PowerSeries.coeff_map, hb0] at hck
    simp only [eq_intCast] at hck
    linarith only [hck]
  -- Finish: 2 * d ≤ |c_k| * d = |a k - b k| ≤ |a k| + |b k| ≤ 2 * (1 - d^2)
  have hak : |a k| ≤ 1 - d ^ 2 := by simpa [ha0] using abs_coeff_le_one_sub_sq ha_orth hk_spec.1
  have hbk : |b k| ≤ 1 - d ^ 2 := by simpa [hb0] using abs_coeff_le_one_sub_sq hb_orth hk_spec.1
  have hlo : 2 * d ≤ |a k - b k| := by
    rw [hak_sub_bk, abs_mul, abs_of_pos hd_pos]
    nlinarith only [hck_abs_ge2, hd_pos]
  have hhi : |a k - b k| ≤ 2 * (1 - d ^ 2) := by
    have htri := abs_sub (a k) (b k)
    linarith only [htri, hak, hbk]
  linarith only [hlo, hhi]

private lemma hasOddCoeffs_neg {f : ℤ[X]}
    (hodd : LehmerMahlerMeasureProblem.Polynomial.HasOddCoeffs f) :
    LehmerMahlerMeasureProblem.Polynomial.HasOddCoeffs (-f) := by
  intro i hi
  rw [Polynomial.natDegree_neg] at hi
  rw [Polynomial.coeff_neg]
  exact (hodd i hi).neg

end OddMahlerProof

theorem OddMahlerProof.odd_coeffs (f : ℤ[X])
    (hf : LehmerMahlerMeasureProblem.mahlerMeasureZ f > 1) (hf' : f.reverse ≠ f)
    (hf'' : f.reverse ≠ -f) (hodd : LehmerMahlerMeasureProblem.Polynomial.HasOddCoeffs f) :
    LehmerMahlerMeasureProblem.mahlerMeasureZ f ≥ LehmerMahlerMeasureProblem.mahlerMeasureZ (X^2 - X - 1) := by
  revert f hf hf' hf'' hodd
  intro f hf hf' hf'' hodd
  obtain ⟨φ, hφ1, hφ2, hφeq, hMφ⟩ := OddMahlerProof.mahlerMeasureZ_golden
  rw [hMφ]
  suffices hpos_lc : ∀ g : ℤ[X], LehmerMahlerMeasureProblem.mahlerMeasureZ g > 1 →
      g.reverse ≠ g → g.reverse ≠ -g →
      LehmerMahlerMeasureProblem.Polynomial.HasOddCoeffs g → 0 < g.leadingCoeff →
      φ ≤ LehmerMahlerMeasureProblem.mahlerMeasureZ g by
    have hf_ne : f ≠ 0 := by
      intro h0
      rw [h0] at hf
      simp [LehmerMahlerMeasureProblem.mahlerMeasureZ,
        LehmerMahlerMeasureProblem.mahlerMeasure] at hf
      norm_num at hf
    have hlc_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
    rcases lt_or_gt_of_ne hlc_ne with hneg | hpos
    · have h1 := hpos_lc (-f)
        (by rwa [OddMahlerProof.mahlerMeasureZ_neg])
        (by rw [Polynomial.reverse_neg]; exact neg_inj.not.mpr hf')
        (by rw [Polynomial.reverse_neg, neg_neg]; exact fun h => hf'' (neg_eq_iff_eq_neg.mp h))
        (OddMahlerProof.hasOddCoeffs_neg hodd)
        (by rw [Polynomial.leadingCoeff_neg]; omega)
      rwa [OddMahlerProof.mahlerMeasureZ_neg] at h1
    · exact hpos_lc f hf hf' hf'' hodd hpos
  intro g hgf hgf' hgf'' hgodd hglc
  have hgc0_odd : Odd (g.coeff 0) := hgodd 0 (Nat.zero_le _)
  have hgc0_ne : g.coeff 0 ≠ 0 := by
    intro h0; rw [h0] at hgc0_odd; obtain ⟨k, hk⟩ := hgc0_odd; omega
  by_cases hlc2 : 2 ≤ g.leadingCoeff
  · have hge := OddMahlerProof.mahlerMeasureZ_ge_abs_leadingCoeff g
    have h2 : (2 : ℝ) ≤ |(g.leadingCoeff : ℝ)| := by
      have : (2 : ℝ) ≤ (g.leadingCoeff : ℝ) := by exact_mod_cast hlc2
      rw [abs_of_nonneg (by linarith)]
      exact this
    linarith
  · have hmon : g.Monic := by rw [Polynomial.Monic]; omega
    by_cases hc02 : 2 ≤ |g.coeff 0|
    · have hge := OddMahlerProof.mahlerMeasureZ_ge_abs_coeff_zero g
      have h2 : (2 : ℝ) ≤ |(g.coeff 0 : ℝ)| := by exact_mod_cast hc02
      linarith
    · have hc0_pm : g.coeff 0 = 1 ∨ g.coeff 0 = -1 := by
        have h1 : |g.coeff 0| ≤ 1 := by omega
        have h2 : -1 ≤ g.coeff 0 ∧ g.coeff 0 ≤ 1 := abs_le.mp h1
        omega
      have hd := OddMahlerProof.odd_reduced hmon hc0_pm hgf hgf' hgf'' hgodd
      exact OddMahlerProof.ge_golden_of_inv_sq_add_inv_le_one hgf hφ1 hφeq hd
