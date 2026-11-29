module

public import LehmerMahler.Defs
public import Mathlib

@[expose] public section

/-!
# Smyth's Theorem on Non-Reciprocal Polynomials

A self-contained proof of Smyth's 1971 theorem: every irreducible non-reciprocal integer
polynomial `f` with `mahlerMeasureZ f > 1` satisfies
`mahlerMeasureZ f ≥ mahlerMeasureZ (X ^ 3 - X - 1)`.
-/

open Polynomial Complex Real

namespace SmythProof

/- ### Section 1: Exact Mahler measure of X^3 - X - 1 -/

private lemma exists_plastic_constant :
    ∃ θ : ℝ, 1 < θ ∧ θ < 2 ∧ θ ^ 3 - θ - 1 = 0 := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ 3 - x - 1) (Set.Icc 1 2) := by
    fun_prop
  have h0 : (0 : ℝ) ∈ Set.Icc ((1 : ℝ) ^ 3 - 1 - 1) ((2 : ℝ) ^ 3 - 2 - 1) := by
    norm_num
  obtain ⟨θ, hθIcc, hθeq⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hcont h0
  refine ⟨θ, ?_, ?_, hθeq⟩
  · refine lt_of_le_of_ne hθIcc.1 ?_
    rintro rfl
    norm_num at hθeq
  · refine lt_of_le_of_ne hθIcc.2 ?_
    rintro rfl
    norm_num at hθeq

private lemma plastic_gt_six_fifths {θ : ℝ} (h1 : 1 < θ) (heq : θ ^ 3 - θ - 1 = 0) :
    (6 : ℝ) / 5 < θ := by
  by_contra h
  push Not at h
  have h3 : θ ^ 3 - θ - 1 < 0 := by
    have : (θ - 6 / 5) * (θ ^ 2 + 6 / 5 * θ + 11 / 25) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith)
    nlinarith
  linarith

private lemma quadratic_factor_root_norm_lt_one {θ : ℝ} (h1 : 1 < θ)
    (heq : θ ^ 3 - θ - 1 = 0) {z : ℂ}
    (hz : z ^ 2 + (θ : ℂ) * z + ((θ ^ 2 - 1 : ℝ) : ℂ) = 0) : ‖z‖ < 1 := by
  have h65 : (6 : ℝ) / 5 < θ := plastic_gt_six_fifths h1 heq
  have hre : z.re ^ 2 - z.im ^ 2 + θ * z.re + (θ ^ 2 - 1) = 0 := by
    have h := congr_arg Complex.re hz
    simp only [add_re, mul_re, sq, ofReal_re, ofReal_im, zero_mul, sub_zero, zero_re] at h
    linarith
  have him : 2 * z.re * z.im + θ * z.im = 0 := by
    have h := congr_arg Complex.im hz
    simp only [add_im, mul_im, sq, ofReal_re, ofReal_im, zero_mul, add_zero, zero_im] at h
    linarith
  have him_ne : z.im ≠ 0 := by
    intro him0
    rw [him0] at hre
    have : 4 * (z.re + θ / 2) ^ 2 + (3 * θ ^ 2 - 4) = 0 := by linarith
    nlinarith
  have hzre : z.re = -θ / 2 := by
    have : (2 * z.re + θ) * z.im = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h him_ne
  have hnsq : ‖z‖ ^ 2 = θ ^ 2 - 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  have hlt1 : θ ^ 2 - 1 < 1 := by
    have : θ * (θ ^ 2 - 1) = 1 := by linarith
    nlinarith
  have hnn : 0 ≤ ‖z‖ := norm_nonneg z
  nlinarith

private lemma mahlerMeasureZ_plastic :
    ∃ θ : ℝ, 1 < θ ∧ θ < 2 ∧ θ ^ 3 - θ - 1 = 0 ∧
      LehmerMahlerMeasureProblem.mahlerMeasureZ (X ^ 3 - X - 1) = θ := by
  obtain ⟨θ, h1, h2, heq⟩ := exists_plastic_constant
  refine ⟨θ, h1, h2, heq, ?_⟩
  unfold LehmerMahlerMeasureProblem.mahlerMeasureZ LehmerMahlerMeasureProblem.mahlerMeasure
  set p : ℂ[X] := (X ^ 3 - X - 1 : ℤ[X]).map (algebraMap ℤ ℂ)
  have hp_eq : p = X ^ 3 - X - 1 := by
    simp [p, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  set q : ℂ[X] := X ^ 2 + C (θ : ℂ) * X + C ((θ ^ 2 - 1 : ℝ) : ℂ)
  have hfac : p = (X - C (θ : ℂ)) * q := by
    rw [hp_eq]
    have hθC : (θ : ℂ) ^ 3 - (θ : ℂ) - 1 = 0 := by exact_mod_cast heq
    have hsub : C ((θ ^ 2 - 1 : ℝ) : ℂ) = C (θ : ℂ) ^ 2 - 1 := by
      push_cast; simp only [map_sub, map_pow, map_one]
    have hC3 : C (θ : ℂ) ^ 3 - C (θ : ℂ) - 1 = 0 := by
      rw [← map_pow, ← map_sub, ← map_one C, ← map_sub, hθC, map_zero]
    rw [show q = X ^ 2 + C (θ : ℂ) * X + (C (θ : ℂ) ^ 2 - 1) by simp only [q, hsub]]
    linear_combination hC3
  have hp_monic : p.Monic := by
    rw [hfac]
    refine (Polynomial.monic_X_sub_C _).mul ?_
    have hq_monic : q.Monic := by
      unfold q
      have hdeg1 : (C (θ : ℂ) * X + C ((θ ^ 2 - 1 : ℝ) : ℂ)).degree < (X ^ 2 : ℂ[X]).degree := by
        calc (C (θ : ℂ) * X + C ((θ ^ 2 - 1 : ℝ) : ℂ)).degree
            ≤ max (C (θ : ℂ) * X).degree (C ((θ ^ 2 - 1 : ℝ) : ℂ)).degree := degree_add_le _ _
          _ < (X ^ 2 : ℂ[X]).degree := by
              rw [max_lt_iff]
              constructor
              · calc (C (θ : ℂ) * X).degree ≤ (C (θ : ℂ)).degree + X.degree := degree_mul_le _ _
                  _ ≤ 0 + 1 := add_le_add degree_C_le (by simp)
                  _ < 2 := by decide
                  _ = (X ^ 2 : ℂ[X]).degree := by simp
              · calc (C ((θ ^ 2 - 1 : ℝ) : ℂ)).degree ≤ 0 := degree_C_le
                  _ < 2 := by decide
                  _ = (X ^ 2 : ℂ[X]).degree := by simp
      rw [add_assoc]
      exact (monic_X_pow 2).add_of_left hdeg1
    exact hq_monic
  have hp_ne : p ≠ 0 := hp_monic.ne_zero
  rw [hp_monic.leadingCoeff, norm_one, one_mul, hfac]
  rw [Polynomial.roots_mul (by rwa [← hfac])]
  rw [Multiset.map_add, Multiset.prod_add, Polynomial.roots_X_sub_C]
  have hq_prod : (q.roots.map (fun z : ℂ => max 1 ‖z‖)).prod = 1 := by
    refine Multiset.prod_eq_one fun r hr => ?_
    rw [Multiset.mem_map] at hr
    obtain ⟨z, hz, rfl⟩ := hr
    have hq_ne : q ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hfac
      exact hp_ne hfac
    have heval : q.eval z = 0 := (Polynomial.mem_roots hq_ne).mp hz
    have hzeq : z ^ 2 + (θ : ℂ) * z + ((θ ^ 2 - 1 : ℝ) : ℂ) = 0 := by
      simpa [q] using heval
    have hlt := quadratic_factor_root_norm_lt_one h1 heq hzeq
    exact max_eq_left hlt.le
  rw [hq_prod, mul_one, Multiset.map_singleton, Multiset.prod_singleton]
  rw [Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ θ)]
  exact max_eq_right h1.le

private lemma ge_plastic_of_inv_cube_add_sq_le_one {M θ : ℝ} (hM : 1 < M)
    (hθ1 : 1 < θ) (hθeq : θ ^ 3 - θ - 1 = 0)
    (hd : (1 / M) ^ 3 + (1 / M) ^ 2 ≤ 1) : θ ≤ M := by
  have hMpos : 0 < M := by linarith
  have hM3 : 1 + M ≤ M ^ 3 := by
    have h1 : ((1 / M) ^ 3 + (1 / M) ^ 2) * M ^ 3 ≤ 1 * M ^ 3 :=
      mul_le_mul_of_nonneg_right hd (by positivity)
    have h2 : ((1 / M) ^ 3 + (1 / M) ^ 2) * M ^ 3 = 1 + M := by
      field_simp
    linarith
  have hfac : (M - θ) * (M ^ 2 + M * θ + θ ^ 2 - 1) = (M ^ 3 - M - 1) - (θ ^ 3 - θ - 1) := by
    ring
  have hpos : 0 < M ^ 2 + M * θ + θ ^ 2 - 1 := by nlinarith
  have hnn : 0 ≤ (M - θ) * (M ^ 2 + M * θ + θ ^ 2 - 1) := by linarith
  by_contra hlt
  push Not at hlt
  have : (M - θ) * (M ^ 2 + M * θ + θ ^ 2 - 1) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) hpos
  linarith

/- ### Section 2: Algebraic reduction of f : ℤ[X] -/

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

private lemma mahlerMeasureZ_X :
    LehmerMahlerMeasureProblem.mahlerMeasureZ (X : ℤ[X]) = 1 := by
  unfold LehmerMahlerMeasureProblem.mahlerMeasureZ LehmerMahlerMeasureProblem.mahlerMeasure
  simp

private lemma mahlerMeasureZ_X_sub_one :
    LehmerMahlerMeasureProblem.mahlerMeasureZ (X - 1 : ℤ[X]) = 1 := by
  unfold LehmerMahlerMeasureProblem.mahlerMeasureZ LehmerMahlerMeasureProblem.mahlerMeasure
  have hmap : ((X - 1 : ℤ[X]).map (algebraMap ℤ ℂ)) = X - C (1 : ℂ) := by simp
  rw [hmap, (Polynomial.monic_X_sub_C _).leadingCoeff, norm_one, one_mul,
    Polynomial.roots_X_sub_C]
  simp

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
      congr 1
      ext a
      simp
    rw [hmap0] at hev0
    have hnorm0 : ‖fc.eval 0‖ = ‖fc.leadingCoeff‖ * (fc.roots.map (fun a : ℂ => ‖a‖)).prod := by
      rw [hev0, norm_mul, multiset_norm_prod, Multiset.map_map]
      congr 2
      ext a
      simp
    have hfc0 : ‖fc.eval 0‖ = |(f.coeff 0 : ℝ)| := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
      simp [Complex.norm_intCast]
    have hle : (fc.roots.map (fun a : ℂ => ‖a‖)).prod ≤
        (fc.roots.map (fun a : ℂ => max 1 ‖a‖)).prod :=
      multiset_prod_le_prod_map fc.roots _ _ (fun a _ => norm_nonneg a)
        (fun a _ => le_max_right 1 ‖a‖)
    rw [← hfc0, hnorm0]
    exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)

private lemma int_poly_unit_eq_pm_one {u : ℤ[X]} (hu : IsUnit u) : u = 1 ∨ u = -1 := by
  rw [Polynomial.isUnit_iff] at hu
  obtain ⟨c, hc, hcu⟩ := hu
  rcases Int.isUnit_iff.mp hc with rfl | rfl
  · left; simpa using hcu.symm
  · right; simpa using hcu.symm

private lemma reduced_properties {f : ℤ[X]} (hi : Irreducible f)
    (hf : LehmerMahlerMeasureProblem.mahlerMeasureZ f > 1) (hf' : f.reverse ≠ f) :
    f ≠ 0 ∧ 1 ≤ f.natDegree ∧ f.coeff 0 ≠ 0 ∧ f.reverse ≠ -f := by
  have hf0 : f ≠ 0 := hi.ne_zero
  have hdeg : 1 ≤ f.natDegree := by
    by_contra h
    have h0 : f.natDegree = 0 := by omega
    have hC : f = C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
    apply hf'
    conv_lhs => rw [hC]
    rw [Polynomial.reverse_C, ← hC]
  have hc0 : f.coeff 0 ≠ 0 := by
    intro h0
    have hdvd : (X : ℤ[X]) ∣ f := by
      rw [Polynomial.X_dvd_iff]
      exact h0
    have hnu : ¬ IsUnit (X : ℤ[X]) := by
      intro hu
      rcases int_poly_unit_eq_pm_one hu with h | h
      · have := congr_arg Polynomial.natDegree h; simp at this
      · have := congr_arg Polynomial.natDegree h; simp at this
    obtain ⟨u, hu⟩ := hdvd
    rcases hi.isUnit_or_isUnit hu with hXu | huu
    · exact hnu hXu
    · rcases int_poly_unit_eq_pm_one huu with rfl | rfl
      · rw [mul_one] at hu
        rw [hu, mahlerMeasureZ_X] at hf
        linarith
      · rw [mul_neg_one] at hu
        rw [hu, mahlerMeasureZ_neg, mahlerMeasureZ_X] at hf
        linarith
  have hrev_neg : f.reverse ≠ -f := by
    intro hneg
    have hev : f.reverse.eval 1 = f.eval 1 := by
      let : Invertible (1 : ℤ) := invertibleOne
      have h := Polynomial.eval₂_reverse_mul_pow (RingHom.id ℤ) (1 : ℤ) f
      simp only [invOf_one, one_pow, mul_one, Polynomial.eval₂_id] at h
      exact h
    have h1 : f.eval 1 = 0 := by
      have h2 : f.reverse.eval 1 = -(f.eval 1) := by rw [hneg]; simp
      omega
    have hdvd : (X - 1 : ℤ[X]) ∣ f := by
      rw [show (X - 1 : ℤ[X]) = X - C (1 : ℤ) by simp, Polynomial.dvd_iff_isRoot]
      exact h1
    have hnu : ¬ IsUnit (X - 1 : ℤ[X]) := by
      intro hu
      rcases int_poly_unit_eq_pm_one hu with h | h
      · have := congr_arg (Polynomial.eval 1) h; simp at this
      · have := congr_arg (Polynomial.eval 1) h; simp at this
    obtain ⟨u, hu⟩ := hdvd
    rcases hi.isUnit_or_isUnit hu with hXu | huu
    · exact hnu hXu
    · rcases int_poly_unit_eq_pm_one huu with rfl | rfl
      · rw [mul_one] at hu
        rw [hu, mahlerMeasureZ_X_sub_one] at hf
        linarith
      · rw [mul_neg_one] at hu
        rw [hu, mahlerMeasureZ_neg, mahlerMeasureZ_X_sub_one] at hf
        linarith
  exact ⟨hf0, hdeg, hc0, hrev_neg⟩

private lemma no_unit_circle_root {f : ℤ[X]} (hi : Irreducible f) (hmon : f.Monic)
    (hc0 : f.coeff 0 = 1 ∨ f.coeff 0 = -1) (hf' : f.reverse ≠ f) (hf'' : f.reverse ≠ -f)
    {α : ℂ} (hα : α ∈ (f.map (algebraMap ℤ ℂ)).roots) : ‖α‖ ≠ 1 := by
  intro hnorm1
  have hfc_ne : f.map (algebraMap ℤ ℂ) ≠ 0 := by
    intro h0
    exact hi.ne_zero ((Polynomial.map_eq_zero_iff Int.cast_injective).mp h0)
  have hroot : (f.map (algebraMap ℤ ℂ)).eval α = 0 :=
    (Polynomial.mem_roots hfc_ne).mp hα
  have hα_ne : α ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnorm1; norm_num at hnorm1
  have hstar_inv : starRingEnd ℂ α = α⁻¹ := by
    have h1 : α * starRingEnd ℂ α = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1]; norm_num
    exact mul_left_cancel₀ hα_ne (by rw [h1, mul_inv_cancel₀ hα_ne])
  have hroot_star : (f.map (algebraMap ℤ ℂ)).eval (starRingEnd ℂ α) = 0 := by
    have h1 : Polynomial.eval (starRingEnd ℂ α) (f.map (algebraMap ℤ ℂ)) =
        starRingEnd ℂ (Polynomial.eval α (f.map (algebraMap ℤ ℂ))) := by
      rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range,
        Polynomial.eval₂_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow]
      simp
    rw [h1, hroot, map_zero]
  have hroot_rev : (f.reverse.map (algebraMap ℤ ℂ)).eval α = 0 := by
    have hstar_ne : starRingEnd ℂ α ≠ 0 := by rw [hstar_inv]; exact inv_ne_zero hα_ne
    let : Invertible (starRingEnd ℂ α) := invertibleOfNonzero hstar_ne
    have hinv : (⅟(starRingEnd ℂ α) : ℂ) = α := by
      rw [invOf_eq_inv, hstar_inv, inv_inv]
    rw [Polynomial.eval_map, ← hinv, Polynomial.eval₂_reverse_eq_zero_iff]
    simpa [Polynomial.eval_map] using hroot_star
  set fQ : ℚ[X] := f.map (algebraMap ℤ ℚ)
  set frQ : ℚ[X] := f.reverse.map (algebraMap ℤ ℚ)
  have hfQ_irr : Irreducible fQ :=
    (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map hmon).mp hi
  set gQ : ℚ[X] := EuclideanDomain.gcd fQ frQ
  have hgQ_eval : (gQ.map (algebraMap ℚ ℂ)).eval α = 0 := by
    have hbez : gQ = fQ * EuclideanDomain.gcdA fQ frQ + frQ * EuclideanDomain.gcdB fQ frQ :=
      EuclideanDomain.gcd_eq_gcd_ab fQ frQ
    have hcomp : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℂ :=
      RingHom.ext fun n => by simp
    have hfQ_ev : (fQ.map (algebraMap ℚ ℂ)).eval α = 0 := by
      rw [Polynomial.map_map, hcomp]; exact hroot
    have hfrQ_ev : (frQ.map (algebraMap ℚ ℂ)).eval α = 0 := by
      rw [Polynomial.map_map, hcomp]; exact hroot_rev
    rw [hbez, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, hfQ_ev, hfrQ_ev]
    simp
  have hgQ_not_unit : ¬ IsUnit gQ := by
    intro hu
    rw [Polynomial.isUnit_iff] at hu
    obtain ⟨c, hc, hcg⟩ := hu
    rw [← hcg, Polynomial.map_C, Polynomial.eval_C] at hgQ_eval
    have hc0' : c = 0 := by simpa using hgQ_eval
    exact hc.ne_zero hc0'
  have hgQ_dvd_fQ : gQ ∣ fQ := EuclideanDomain.gcd_dvd_left fQ frQ
  have hfQ_dvd_gQ : fQ ∣ gQ := by
    obtain ⟨u, hu⟩ := hgQ_dvd_fQ
    rcases hfQ_irr.isUnit_or_isUnit hu with hgu | huu
    · exact absurd hgu hgQ_not_unit
    · obtain ⟨v, rfl⟩ := huu
      exact ⟨↑v⁻¹, by rw [hu, mul_assoc, Units.mul_inv, mul_one]⟩
  have hfQ_dvd_frQ : fQ ∣ frQ := dvd_trans hfQ_dvd_gQ (EuclideanDomain.gcd_dvd_right fQ frQ)
  obtain ⟨qQ, hqQ⟩ := hfQ_dvd_frQ
  have hfr_deg : f.reverse.natDegree = f.natDegree := by
    rw [Polynomial.reverse_natDegree]
    have htd : f.natTrailingDegree = 0 := by
      rw [Polynomial.natTrailingDegree_eq_zero]
      right
      rcases hc0 with h | h <;> omega
    omega
  have hqQ_ne : qQ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hqQ
    have hfr0 : f.reverse = 0 :=
      (Polynomial.map_eq_zero_iff Rat.intCast_injective).mp hqQ
    exact hi.ne_zero ((Polynomial.reverse_eq_zero).mp hfr0)
  have hqQ_deg : qQ.natDegree = 0 := by
    have h1 : frQ.natDegree = f.reverse.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Rat.intCast_injective _
    have h2 : fQ.natDegree = f.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Rat.intCast_injective _
    have h3 : frQ.natDegree = fQ.natDegree + qQ.natDegree := by
      rw [hqQ, Polynomial.natDegree_mul hfQ_irr.ne_zero hqQ_ne]
    omega
  have hqQ_C : qQ = C (qQ.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hqQ_deg
  have hlc_eq : frQ.leadingCoeff = fQ.leadingCoeff * qQ.coeff 0 := by
    rw [hqQ, Polynomial.leadingCoeff_mul]
    conv_lhs => rw [hqQ_C]
    rw [Polynomial.leadingCoeff_C]
  have hfQ_lc : fQ.leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff_map_of_injective Rat.intCast_injective, hmon.leadingCoeff,
      map_one]
  have hfrQ_lc : frQ.leadingCoeff = (f.coeff 0 : ℚ) := by
    rw [Polynomial.leadingCoeff_map_of_injective Rat.intCast_injective,
      Polynomial.reverse_leadingCoeff]
    have htd : f.natTrailingDegree = 0 := by
      rw [Polynomial.natTrailingDegree_eq_zero]
      right; rcases hc0 with h | h <;> omega
    rw [Polynomial.trailingCoeff, htd]
    simp
  have hqc : qQ.coeff 0 = (f.coeff 0 : ℚ) := by
    rw [hfQ_lc, one_mul, hfrQ_lc] at hlc_eq
    exact hlc_eq.symm
  rw [hqQ_C, hqc] at hqQ
  rcases hc0 with h1 | hm1
  · rw [h1, Int.cast_one, map_one, mul_one] at hqQ
    exact hf' (Polynomial.map_injective (algebraMap ℤ ℚ) Rat.intCast_injective hqQ)
  · rw [hm1, Int.cast_neg, Int.cast_one, map_neg, map_one, mul_neg_one, ← Polynomial.map_neg] at hqQ
    exact hf'' (Polynomial.map_injective (algebraMap ℤ ℚ) Rat.intCast_injective hqQ)

/- ### Section 3: Taylor coefficients and unit-circle Parseval orthogonality -/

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
  have hlim1 : Filter.Tendsto (fun t : ℝ => ((t : ℂ)⁻¹) * (F (z + (t : ℂ)) - F z))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (deriv F z)) := by
    have h0 := hd1.tendsto_slope_zero
    have hcomp : Filter.Tendsto (fun t : ℝ => (t : ℂ)) (nhdsWithin 0 {(0 : ℝ)}ᶜ)
        (nhdsWithin 0 {(0 : ℂ)}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact Complex.ofReal_ne_zero.mpr (Set.mem_compl_singleton_iff.mp ht)
    simpa [Function.comp_def, smul_eq_mul] using h0.comp hcomp
  have hlim2 : Filter.Tendsto (fun t : ℝ => ((t : ℂ)⁻¹) * (F (starRingEnd ℂ z + (t : ℂ)) - F (starRingEnd ℂ z)))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (deriv F (starRingEnd ℂ z))) := by
    have h0 := hd2.tendsto_slope_zero
    have hcomp : Filter.Tendsto (fun t : ℝ => (t : ℂ)) (nhdsWithin 0 {(0 : ℝ)}ᶜ)
        (nhdsWithin 0 {(0 : ℂ)}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact Complex.ofReal_ne_zero.mpr (Set.mem_compl_singleton_iff.mp ht)
    simpa [Function.comp_def, smul_eq_mul] using h0.comp hcomp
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
  | zero =>
    intro z hz
    simpa using hconj z hz
  | succ n ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    exact deriv_conj_symm (iteratedDeriv_differentiableOn Metric.isOpen_ball hdiff n) ih hz

private lemma integral_exp_int_mul_I (k : ℤ) :
    (∫ θ in (0 : ℝ)..(2 * π), Complex.exp ((k : ℂ) * (θ : ℂ) * I)) =
      if k = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp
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
    rw [h1]
    simp

private lemma taylor_orthogonality_of_unit_circle {F : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hdiff : DifferentiableOn ℂ F (Metric.ball 0 R))
    (hconj : ∀ z ∈ Metric.ball 0 R, F (starRingEnd ℂ z) = starRingEnd ℂ (F z))
    (hnorm : ∀ z : ℂ, ‖z‖ = 1 → ‖F z‖ = 1) :
    let a : ℕ → ℝ := fun n => (iteratedDeriv n F 0 / (n.factorial : ℂ)).re
    (∀ n : ℕ, (a n : ℂ) = iteratedDeriv n F 0 / (n.factorial : ℂ)) ∧
    Summable (fun n => |a n|) ∧
    (∀ m : ℕ, HasSum (fun n => a n * a (n + m)) (if m = 0 then 1 else 0)) := by
  intro a
  have h0mem : (0 : ℂ) ∈ Metric.ball 0 R := by
    simp only [Metric.mem_ball, dist_self]
    linarith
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
  have hrpos : (0 : NNReal) < r := by
    exact_mod_cast (by linarith : (0 : ℝ) < (r : ℝ))
  have hsub : Metric.closedBall (0 : ℂ) (r : ℝ) ⊆ Metric.ball 0 R := by
    intro z hz
    simp only [Metric.mem_closedBall, dist_zero_right] at hz
    simp only [Metric.mem_ball, dist_zero_right]
    linarith
  set p := cauchyPowerSeries F 0 r
  have hfps : HasFPowerSeriesOnBall F p 0 r :=
    (hdiff.mono hsub).hasFPowerSeriesOnBall hrpos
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
    have h1 : (fun _ : Fin n => z) = (fun _ : Fin n => z • (1 : ℂ)) := by
      ext _; simp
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
      ext n
      rw [hp_one n, Complex.norm_real, Real.norm_eq_abs]
    rwa [heq] at hsn
  have hhasSum_z : ∀ z : ℂ, ‖z‖ ≤ 1 → HasSum (fun n => (a n : ℂ) * z ^ n) (F z) := by
    intro z hz
    have hze : z ∈ Metric.eball (0 : ℂ) r := by
      rw [Metric.mem_eball, edist_zero_right]
      have hz' : ‖z‖ₑ ≤ (1 : ENNReal) := by
        rw [enorm_eq_nnnorm]
        exact_mod_cast hz
      exact lt_of_le_of_lt hz' (by exact_mod_cast hr1)
    have hs := hfps.hasSum hze
    rw [zero_add] at hs
    simpa [hp_apply] using hs
  refine ⟨hcoeff_cast, hsummable_abs, ?_⟩
  intro m
  set C : ℝ := ∑' n, |a n|
  have hC_nn : 0 ≤ C := tsum_nonneg fun n => abs_nonneg (a n)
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
      ext n
      rw [← Complex.exp_nat_mul]
      congr 2; ring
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
      have hcont : Continuous (G N) := by
        have hScont : Continuous (S N) := by
          unfold S
          refine continuous_finsetSum _ fun n _ => ?_
          fun_prop
        have hSconj : Continuous (fun θ => starRingEnd ℂ (S N θ)) :=
          Complex.continuous_conj.comp hScont
        exact (hScont.mul hSconj).mul (by fun_prop)
      exact hcont.aestronglyMeasurable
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
      have hz1 : ‖Complex.exp ((θ : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
      have hF1 : ‖F (Complex.exp ((θ : ℂ) * I))‖ = 1 := hnorm _ hz1
      have hmul1 : F (Complex.exp ((θ : ℂ) * I)) * starRingEnd ℂ (F (Complex.exp ((θ : ℂ) * I))) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hF1]
        norm_num
      simp only [G_lim, hmul1, one_mul, Int.cast_neg, Int.cast_natCast]
    rw [hfun, integral_exp_int_mul_I (-(m : ℤ))]
    simp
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
        rw [← Complex.exp_conj]
        congr 1
        simp only [map_mul, map_natCast, Complex.conj_ofReal, Complex.conj_I]
        ring
      rw [hconj_exp]
      have hexp_add : Complex.exp ((j : ℂ) * (θ : ℂ) * I) *
          Complex.exp (-(k : ℂ) * (θ : ℂ) * I) * Complex.exp (-(m : ℂ) * (θ : ℂ) * I) =
          Complex.exp ((((j : ℤ) - (k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * I) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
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
        · intro k _
          exact Continuous.intervalIntegrable (by fun_prop) 0 (2 * π)
      rw [Finset.sum_congr rfl hinner_int]
      rw [Finset.sum_comm]
      have hinner : ∀ k ∈ Finset.range N,
          (∑ j ∈ Finset.range N, ((a j * a k : ℝ) : ℂ) *
            (if (j : ℤ) - (k : ℤ) - (m : ℤ) = 0 then (2 * π : ℂ) else 0)) =
          if k < N - m then (2 * π : ℂ) * ((a k * a (k + m) : ℝ) : ℂ) else 0 := by
        intro k _
        have hiff : ∀ j : ℕ, ((j : ℤ) - (k : ℤ) - (m : ℤ) = 0) ↔ j = k + m := by
          intro j; omega
        simp_rw [hiff]
        split_ifs with hk
        · have hmem : k + m ∈ Finset.range N := Finset.mem_range.mpr (by omega)
          rw [Finset.sum_eq_single (k + m)]
          · simp only [↓reduceIte]; push_cast; ring
          · intro j _ hne; simp [hne]
          · intro habs; exact absurd hmem habs
        · refine Finset.sum_eq_zero fun j hj => ?_
          have hjlt := Finset.mem_range.mp hj
          have hne : j ≠ k + m := by omega
          simp [hne]
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
      have hfilt : (Finset.range N).filter (fun k => k < N - m) = Finset.range (N - m) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hfilt, Finset.mul_sum]
    · intro j _
      refine Continuous.intervalIntegrable ?_ 0 (2 * π)
      refine continuous_finsetSum _ fun k _ => ?_
      fun_prop
  have h2pi_ne : (2 * π : ℂ) ≠ 0 := by
    have : (2 * π : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    exact_mod_cast this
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
    have h3 := (h1.const_mul (2 * π : ℂ)⁻¹)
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
    have h6 := (Complex.continuous_re.tendsto _).comp h3
    simpa [Function.comp_def] using h6
  have hsum_norm : Summable (fun k : ℕ => ‖a k * a (k + m)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (hsummable_abs.mul_left C)
    intro k
    rw [Real.norm_eq_abs, abs_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hle_C (k + m)) (abs_nonneg _)
  exact (hasSum_iff_tendsto_nat_of_summable_norm hsum_norm).mpr htend_shift

/- ### Section 4: Formal Power Series Bridge and Construction of g, h, g₁, h₁ -/

private noncomputable def toCPS (F : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => iteratedDeriv n F 0 / (n.factorial : ℂ)

private lemma toCPS_congr {F G : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (h : Set.EqOn F G (Metric.ball 0 R)) : toCPS F = toCPS G := by
  ext n
  simp only [toCPS, PowerSeries.coeff_mk]
  have h0 : (0 : ℂ) ∈ Metric.ball 0 R := by simp [hR]
  rw [h.iteratedDeriv_of_isOpen Metric.isOpen_ball n h0]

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
    ((hF.contDiffOn Metric.isOpen_ball).contDiffAt (Metric.isOpen_ball.mem_nhds h0))
  have hGc : ContDiffAt ℂ n G 0 :=
    ((hG.contDiffOn Metric.isOpen_ball).contDiffAt (Metric.isOpen_ball.mem_nhds h0))
  have hadd := iteratedDeriv_add hFc hGc
  change iteratedDeriv n (F + G) 0 / (n.factorial : ℂ) = _
  rw [hadd, add_div]

private lemma toCPS_sub {F G : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hF : DifferentiableOn ℂ F (Metric.ball 0 R))
    (hG : DifferentiableOn ℂ G (Metric.ball 0 R)) :
    toCPS (fun z => F z - G z) = toCPS F - toCPS G := by
  have h0 : (0 : ℂ) ∈ Metric.ball 0 R := by simp [hR]
  ext n
  simp only [toCPS, PowerSeries.coeff_mk, map_sub]
  have hFc : ContDiffAt ℂ n F 0 :=
    ((hF.contDiffOn Metric.isOpen_ball).contDiffAt (Metric.isOpen_ball.mem_nhds h0))
  have hGc : ContDiffAt ℂ n G 0 :=
    ((hG.contDiffOn Metric.isOpen_ball).contDiffAt (Metric.isOpen_ball.mem_nhds h0))
  have hsub := iteratedDeriv_sub hFc hGc
  change iteratedDeriv n (F - G) 0 / (n.factorial : ℂ) = _
  rw [hsub, sub_div]

private lemma toCPS_mul {F G : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hF : DifferentiableOn ℂ F (Metric.ball 0 R))
    (hG : DifferentiableOn ℂ G (Metric.ball 0 R)) :
    toCPS (fun z => F z * G z) = toCPS F * toCPS G := by
  have h0 : (0 : ℂ) ∈ Metric.ball 0 R := by simp [hR]
  ext n
  simp only [toCPS, PowerSeries.coeff_mul, PowerSeries.coeff_mk]
  have hFc : ContDiffAt ℂ n F 0 :=
    ((hF.contDiffOn Metric.isOpen_ball).contDiffAt (Metric.isOpen_ball.mem_nhds h0))
  have hGc : ContDiffAt ℂ n G 0 :=
    ((hG.contDiffOn Metric.isOpen_ball).contDiffAt (Metric.isOpen_ball.mem_nhds h0))
  have hmul := iteratedDeriv_mul hFc hGc
  change iteratedDeriv n (F * G) 0 / (n.factorial : ℂ) = _
  rw [hmul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    (iteratedDeriv i F 0 / (i.factorial : ℂ)) * (iteratedDeriv j G 0 / (j.factorial : ℂ)))]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hchoose : ((n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ)) =
      (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hni : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hi0 : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hni0 : ((n - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  field_simp [hni, hi0, hni0]
  rw [← hchoose]
  ring

private lemma toCPS_eval_poly (p : ℂ[X]) :
    toCPS (fun z => p.eval z) = (p : PowerSeries ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hdiff_p : DifferentiableOn ℂ (fun z => p.eval z) (Metric.ball 0 1) :=
      p.differentiable.differentiableOn
    have hdiff_q : DifferentiableOn ℂ (fun z => q.eval z) (Metric.ball 0 1) :=
      q.differentiable.differentiableOn
    simp only [Polynomial.eval_add, Polynomial.coe_add]
    rw [toCPS_add zero_lt_one hdiff_p hdiff_q, hp, hq]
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
  rw [hXr, Polynomial.natDegree_X, pow_one, map_neg]
  ring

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

private lemma map_reverse_of_monic (f : ℤ[X]) :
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
  have h1 : (T.map (Polynomial.eval (starRingEnd ℂ z) ∘ fun α : ℂ => X - C α)) =
      ((T.map (starRingEnd ℂ)).map (Polynomial.eval (starRingEnd ℂ z) ∘ fun α : ℂ => X - C α)) := by
    rw [hT]
  rw [h1, Multiset.map_map]
  congr 1
  ext α
  simp

private lemma eval_prod_one_sub_C_mul_X_conj {T : Multiset ℂ}
    (hT : T.map (starRingEnd ℂ) = T) (z : ℂ) :
    ((T.map (fun α : ℂ => 1 - C α * X)).prod).eval (starRingEnd ℂ z) =
      starRingEnd ℂ (((T.map (fun α : ℂ => 1 - C α * X)).prod).eval z) := by
  rw [Polynomial.eval_multiset_prod, Polynomial.eval_multiset_prod, map_multiset_prod,
    Multiset.map_map, Multiset.map_map, Multiset.map_map]
  have h1 : (T.map (Polynomial.eval (starRingEnd ℂ z) ∘ fun α : ℂ => 1 - C α * X)) =
      ((T.map (starRingEnd ℂ)).map (Polynomial.eval (starRingEnd ℂ z) ∘ fun α : ℂ => 1 - C α * X)) := by
    rw [hT]
  rw [h1, Multiset.map_map]
  congr 1
  ext α
  simp

private lemma norm_sq_blaschke_identity (α z : ℂ) :
    ‖1 - starRingEnd ℂ α * z‖ ^ 2 - ‖z - α‖ ^ 2 = (1 - ‖α‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, mul_re, mul_im,
    Complex.conj_re, Complex.conj_im, one_re, one_im]
  ring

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
          have hmul : ‖α‖ * ((1 + 1 / ‖α‖) / 2) = (‖α‖ + 1) / 2 := by
            field_simp [hne]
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

private lemma exists_radius_of_open_nhds_closedBall {R₀ : ℝ} (hR₀ : 1 < R₀) {U : Set ℂ}
    (hUopen : IsOpen U) (hUsub : Metric.closedBall (0 : ℂ) 1 ⊆ U) :
    ∃ R₁ : ℝ, 1 < R₁ ∧ R₁ ≤ R₀ ∧ Metric.ball (0 : ℂ) R₁ ⊆ U := by
  set Rmid : ℝ := (1 + R₀) / 2
  have h1mid : 1 < Rmid := by simp only [Rmid]; linarith
  have hmidR0 : Rmid ≤ R₀ := by simp only [Rmid]; linarith
  set K : Set ℂ := Metric.closedBall (0 : ℂ) Rmid \ U
  by_cases hK : K.Nonempty
  · have hKcomp : IsCompact K := (isCompact_closedBall (0 : ℂ) Rmid).diff hUopen
    obtain ⟨z₀, hz₀K, hmin⟩ := hKcomp.exists_isMinOn hK continuous_norm.continuousOn
    have hz₀_gt1 : 1 < ‖z₀‖ := by
      by_contra hle
      push Not at hle
      have : z₀ ∈ Metric.closedBall (0 : ℂ) 1 := by simpa [Metric.mem_closedBall] using hle
      exact hz₀K.2 (hUsub this)
    refine ⟨min Rmid ‖z₀‖, lt_min h1mid hz₀_gt1, le_trans (min_le_left _ _) hmidR0, ?_⟩
    intro z hz
    simp only [Metric.mem_ball, dist_zero_right] at hz
    by_contra hzU
    have hzK : z ∈ K := ⟨by
      simp only [Metric.mem_closedBall, dist_zero_right]
      exact le_of_lt (lt_of_lt_of_le hz (min_le_left _ _)), hzU⟩
    have hge : ‖z₀‖ ≤ ‖z‖ := hmin hzK
    have hlt : ‖z‖ < ‖z₀‖ := lt_of_lt_of_le hz (min_le_right _ _)
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hK
    refine ⟨Rmid, h1mid, hmidR0, ?_⟩
    intro z hz
    by_contra hzU
    have hzK : z ∈ K := ⟨Metric.ball_subset_closedBall hz, hzU⟩
    rw [hK] at hzK
    exact hzK

private lemma norm_ofReal_eq_one_of_sq_eq_one {x : ℝ} (hx : x ^ 2 = 1) : ‖(x : ℂ)‖ = 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  nlinarith [abs_nonneg x, sq_abs x]

private lemma mobius_norm_eq_one {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖(w - (d : ℂ)) / (1 - (d : ℂ) * w)‖ = 1 := by
  have hsq : ‖w - (d : ℂ)‖ ^ 2 = ‖1 - (d : ℂ) * w‖ ^ 2 := by
    have hwsq : w.re ^ 2 + w.im ^ 2 = 1 := by
      have := congr_arg (fun x : ℝ => x ^ 2) hw
      rw [Complex.sq_norm, Complex.normSq_apply] at this
      simpa [sq] using this
    simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, mul_re, mul_im,
      Complex.ofReal_re, Complex.ofReal_im, one_re, one_im, zero_mul, sub_zero, add_zero]
    linear_combination (1 - d ^ 2) * hwsq
  have hne : ‖1 - (d : ℂ) * w‖ ≠ 0 := by
    intro h0
    have h1 : (d : ℂ) * w = 1 := (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
    have h2 := congr_arg norm h1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd0.le, hw, mul_one, norm_one] at h2
    linarith
  rw [norm_div]
  have heq : ‖w - (d : ℂ)‖ = ‖1 - (d : ℂ) * w‖ := by
    nlinarith only [hsq, norm_nonneg (w - (d : ℂ)), norm_nonneg (1 - (d : ℂ) * w)]
  rw [heq, div_self hne]

private lemma prod_blaschke_le_of_lt_one {T : Multiset ℂ} (hTc : T.map (starRingEnd ℂ) = T)
    (hTlt : ∀ r ∈ T, ‖r‖ < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖((T.map (fun r : ℂ => X - C r)).prod).eval z‖ ≤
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
  refine multiset_prod_le_prod_map T _ _ (fun r _ => norm_nonneg _) fun r hr => ?_
  have hr1 : ‖r‖ < 1 := hTlt r hr
  have hsq := norm_sq_blaschke_identity r z
  have hnn : 0 ≤ (1 - ‖r‖ ^ 2) * (1 - ‖z‖ ^ 2) :=
    mul_nonneg (by nlinarith only [hr1, norm_nonneg r]) (by nlinarith only [hz, norm_nonneg z])
  nlinarith only [hsq, hnn, norm_nonneg (z - r), norm_nonneg (1 - starRingEnd ℂ r * z)]

private lemma prod_blaschke_le_of_gt_one {T : Multiset ℂ} (hTc : T.map (starRingEnd ℂ) = T)
    (hTgt : ∀ r ∈ T, 1 < ‖r‖) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖((T.map (fun r : ℂ => 1 - C r * X)).prod).eval z‖ ≤
      ‖((T.map (fun r : ℂ => X - C r)).prod).eval z‖ := by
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
  refine multiset_prod_le_prod_map T _ _ (fun r _ => norm_nonneg _) fun r hr => ?_
  have hr1 : 1 < ‖r‖ := hTgt r hr
  have hsq := norm_sq_blaschke_identity r z
  have hnp : (1 - ‖r‖ ^ 2) * (1 - ‖z‖ ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by nlinarith only [hr1, norm_nonneg r])
      (by nlinarith only [hz, norm_nonneg z])
  nlinarith only [hsq, hnp, norm_nonneg (z - r), norm_nonneg (1 - starRingEnd ℂ r * z)]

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

/-- Package all data extracted from a reduced non-reciprocal irreducible polynomial `f`. -/
private lemma extract_smyth_sequences {f : ℤ[X]} (hi : Irreducible f) (hmon : f.Monic)
    (hc0 : f.coeff 0 = 1 ∨ f.coeff 0 = -1)
    (hM : 1 < LehmerMahlerMeasureProblem.mahlerMeasureZ f)
    (hf' : f.reverse ≠ f) (hf'' : f.reverse ≠ -f) :
    let d : ℝ := 1 / LehmerMahlerMeasureProblem.mahlerMeasureZ f
    ∃ (a b α β : ℕ → ℝ) (C_ps : PowerSeries ℤ),
      (∀ m : ℕ, HasSum (fun n => a n * a (n + m)) (if m = 0 then 1 else 0)) ∧
      (∀ m : ℕ, HasSum (fun n => b n * b (n + m)) (if m = 0 then 1 else 0)) ∧
      (∀ m : ℕ, HasSum (fun n => α n * α (n + m)) (if m = 0 then 1 else 0)) ∧
      (∀ m : ℕ, HasSum (fun n => β n * β (n + m)) (if m = 0 then 1 else 0)) ∧
      a 0 = d ∧ b 0 = d ∧ α 0 = 0 ∧ β 0 = 0 ∧
      PowerSeries.constantCoeff C_ps = 1 ∧ C_ps ≠ 1 ∧
      PowerSeries.mk a = PowerSeries.map (algebraMap ℤ ℝ) C_ps * PowerSeries.mk b ∧
      PowerSeries.C (1 - d ^ 2) * (PowerSeries.mk α - PowerSeries.mk β) =
        (PowerSeries.map (algebraMap ℤ ℝ) C_ps - 1) *
          (PowerSeries.C d + PowerSeries.mk β) *
          (1 + PowerSeries.C d * PowerSeries.mk α) := by
  intro d
  set M : ℝ := LehmerMahlerMeasureProblem.mahlerMeasureZ f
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
    ext n
    simp [fc, Polynomial.coeff_map]
  have hS_conj : S.map (starRingEnd ℂ) = S := by
    have hcard : S.card = fc.natDegree := hfc_splits.natDegree_eq_card_roots.symm
    have h := Polynomial.roots_map_of_injective_of_card_eq_natDegree (starRingEnd ℂ).injective hcard
    rw [hfc_conj] at h
    exact h
  have hno1 : ∀ r ∈ S, ‖r‖ ≠ 1 := fun r hr => no_unit_circle_root hi hmon hc0 hf' hf'' hr
  set Sm : Multiset ℂ := S.filter (fun r : ℂ => ‖r‖ < 1)
  set Sp : Multiset ℂ := S.filter (fun r : ℂ => 1 < ‖r‖)
  have hS_split : S = Sm + Sp := by
    have h1 := (Multiset.filter_add_not (fun r : ℂ => ‖r‖ < 1) S).symm
    have h2 : S.filter (fun r : ℂ => ¬ ‖r‖ < 1) = Sp := by
      refine Multiset.filter_congr fun r hr => ?_
      have hne := hno1 r hr
      constructor <;> intro h
      · exact lt_of_le_of_ne (not_lt.mp h) hne.symm
      · exact not_lt.mpr h.le
    rw [h2] at h1
    exact h1
  have hSm_conj : Sm.map (starRingEnd ℂ) = Sm := by
    unfold Sm
    conv_rhs => rw [← hS_conj]
    rw [Multiset.filter_map]
    congr 1
    refine Multiset.filter_congr fun r _ => ?_
    simp
  have hSp_conj : Sp.map (starRingEnd ℂ) = Sp := by
    unfold Sp
    conv_rhs => rw [← hS_conj]
    rw [Multiset.filter_map]
    congr 1
    refine Multiset.filter_congr fun r _ => ?_
    simp
  set fm : ℂ[X] := (Sm.map (fun r : ℂ => X - C r)).prod
  set fp : ℂ[X] := (Sp.map (fun r : ℂ => X - C r)).prod
  set fms : ℂ[X] := (Sm.map (fun r : ℂ => 1 - C r * X)).prod
  set fps : ℂ[X] := (Sp.map (fun r : ℂ => 1 - C r * X)).prod
  have hfc_prod : fc = fm * fp := by
    rw [hfc_eq, hS_split, Multiset.map_add, Multiset.prod_add]
  have hfrc_prod : f.reverse.map (algebraMap ℤ ℂ) = fms * fps := by
    rw [map_reverse_of_monic f]
    change fc.reverse = fms * fps
    rw [hfc_eq, reverse_prod_X_sub_C, hS_split, Multiset.map_add, Multiset.prod_add]
  have hfm_conj : ∀ z, fm.eval (starRingEnd ℂ z) = starRingEnd ℂ (fm.eval z) :=
    eval_prod_X_sub_C_conj hSm_conj
  have hfp_conj : ∀ z, fp.eval (starRingEnd ℂ z) = starRingEnd ℂ (fp.eval z) :=
    eval_prod_X_sub_C_conj hSp_conj
  have hfms_conj : ∀ z, fms.eval (starRingEnd ℂ z) = starRingEnd ℂ (fms.eval z) :=
    eval_prod_one_sub_C_mul_X_conj hSm_conj
  have hfps_conj : ∀ z, fps.eval (starRingEnd ℂ z) = starRingEnd ℂ (fps.eval z) :=
    eval_prod_one_sub_C_mul_X_conj hSp_conj
  have hfms_0 : fms.eval 0 = 1 := by
    rw [Polynomial.eval_multiset_prod]
    refine Multiset.prod_eq_one fun x hx => ?_
    rw [Multiset.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    rw [Multiset.mem_map] at hp
    obtain ⟨r, _, rfl⟩ := hp
    simp
  have hfps_0 : fps.eval 0 = 1 := by
    rw [Polynomial.eval_multiset_prod]
    refine Multiset.prod_eq_one fun x hx => ?_
    rw [Multiset.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    rw [Multiset.mem_map] at hp
    obtain ⟨r, _, rfl⟩ := hp
    simp
  have hfp_0_norm : ‖fp.eval 0‖ = M := by
    have hM_eq : M = (S.map (fun r : ℂ => max 1 ‖r‖)).prod := by
      change ‖fc.leadingCoeff‖ * (S.map (fun r : ℂ => max 1 ‖r‖)).prod = _
      rw [hfc_monic.leadingCoeff, norm_one, one_mul]
    rw [hM_eq, hS_split, Multiset.map_add, Multiset.prod_add]
    have hSm_one : (Sm.map (fun r : ℂ => max 1 ‖r‖)).prod = 1 := by
      refine Multiset.prod_eq_one fun x hx => ?_
      rw [Multiset.mem_map] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      exact max_eq_left (Multiset.mem_filter.mp hr).2.le
    have hSp_eq : Sp.map (fun r : ℂ => max 1 ‖r‖) = Sp.map (fun r : ℂ => ‖r‖) := by
      refine Multiset.map_congr rfl fun r hr => ?_
      exact max_eq_right (Multiset.mem_filter.mp hr).2.le
    rw [hSm_one, one_mul, hSp_eq]
    rw [Polynomial.eval_multiset_prod, multiset_norm_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    ext r
    simp
  have hfp_0_im : (fp.eval 0).im = 0 := by
    have h := congr_arg Complex.im (hfp_conj 0)
    simp only [map_zero, Complex.conj_im] at h
    linarith only [h]
  set εp : ℝ := if 0 ≤ (fp.eval 0).re then 1 else -1
  have hεp_sq : εp ^ 2 = 1 := by simp only [εp]; split_ifs <;> norm_num
  have hfp_0_val : fp.eval 0 = ((εp * M : ℝ) : ℂ) := by
    have hnorm : |(fp.eval 0).re| = M := by
      have hre_eq : fp.eval 0 = (((fp.eval 0).re : ℝ) : ℂ) := by
        apply Complex.ext
        · simp
        · simp [hfp_0_im]
      have h1 : ‖fp.eval 0‖ = |(fp.eval 0).re| := by
        conv_lhs => rw [hre_eq]
        rw [Complex.norm_real, Real.norm_eq_abs]
      linarith only [h1, hfp_0_norm]
    apply Complex.ext
    · simp only [Complex.ofReal_re, εp]
      split_ifs with hge
      · rw [one_mul, ← hnorm, abs_of_nonneg hge]
      · rw [neg_one_mul, ← hnorm, abs_of_neg (not_le.mp hge), neg_neg]
    · simp [hfp_0_im]
  set ε : ℝ := (f.coeff 0 : ℝ)
  have hε_sq : ε ^ 2 = 1 := by
    rcases hc0 with h | h <;> simp [ε, h]
  set εm : ℝ := ε * εp
  have hεm_sq : εm ^ 2 = 1 := by simp only [εm]; linear_combination εp ^ 2 * hε_sq + hεp_sq
  have hεm_εp : εm * εp = ε := by simp only [εm]; linear_combination ε * hεp_sq
  have hfm_0_val : fm.eval 0 = ((εm * d : ℝ) : ℂ) := by
    have hprod0 : fm.eval 0 * fp.eval 0 = (ε : ℂ) := by
      have h1 := congr_arg (Polynomial.eval 0) hfc_prod
      rw [Polynomial.eval_mul, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at h1
      simpa [ε] using h1.symm
    rw [hfp_0_val] at hprod0
    have hMne : ((εp * M : ℝ) : ℂ) ≠ 0 := by
      intro h0
      have h0' : εp * M = 0 := Complex.ofReal_eq_zero.mp h0
      have hM0 : M = 0 := by linear_combination εp * h0' - M * hεp_sq
      linarith only [hM, hM0]
    apply mul_right_cancel₀ hMne
    rw [hprod0]
    push_cast
    have h1 : εm * d * (εp * M) = ε := by
      calc εm * d * (εp * M) = (εm * εp) * (d * M) := by ring
        _ = ε * 1 := by rw [hεm_εp, hdM]
        _ = ε := mul_one _
    exact_mod_cast h1.symm
  obtain ⟨R₀, hR₀_gt1, hSmR₀, hSpR₀⟩ := exists_radius_avoiding_roots Sm Sp
    (fun r hr => (Multiset.mem_filter.mp hr).2) (fun r hr => (Multiset.mem_filter.mp hr).2)
  have hfms_ne : ∀ z ∈ Metric.ball (0 : ℂ) R₀, fms.eval z ≠ 0 := by
    intro z hz
    simp only [Metric.mem_ball, dist_zero_right] at hz
    rw [Polynomial.eval_multiset_prod]
    intro h0
    rw [Multiset.prod_eq_zero_iff] at h0
    rw [Multiset.mem_map] at h0
    obtain ⟨p, hp, hp0⟩ := h0
    rw [Multiset.mem_map] at hp
    obtain ⟨r, hr, rfl⟩ := hp
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X] at hp0
    have hrz : ‖r * z‖ = 1 := by
      have : r * z = 1 := (sub_eq_zero.mp hp0).symm
      rw [this, norm_one]
    rw [norm_mul] at hrz
    have hlt : ‖r‖ * ‖z‖ < 1 := by
      calc ‖r‖ * ‖z‖ ≤ ‖r‖ * R₀ := mul_le_mul_of_nonneg_left hz.le (norm_nonneg r)
        _ < 1 := hSmR₀ r hr
    linarith only [hrz, hlt]
  have hfp_ne : ∀ z ∈ Metric.ball (0 : ℂ) R₀, fp.eval z ≠ 0 := by
    intro z hz
    simp only [Metric.mem_ball, dist_zero_right] at hz
    rw [Polynomial.eval_multiset_prod]
    intro h0
    rw [Multiset.prod_eq_zero_iff] at h0
    rw [Multiset.mem_map] at h0
    obtain ⟨p, hp, hp0⟩ := h0
    rw [Multiset.mem_map] at hp
    obtain ⟨r, hr, rfl⟩ := hp
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hp0
    have hzr : z = r := sub_eq_zero.mp hp0
    rw [hzr] at hz
    linarith only [hz, hSpR₀ r hr]
  set g : ℂ → ℂ := fun z => (εm : ℂ) * fm.eval z / fms.eval z
  set h : ℂ → ℂ := fun z => (εp : ℂ) * fps.eval z / fp.eval z
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 R₀) := by
    intro z hz
    refine (((differentiableAt_const _).mul (fm.differentiableAt)).div
      fms.differentiableAt (hfms_ne z hz)).differentiableWithinAt
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 R₀) := by
    intro z hz
    refine (((differentiableAt_const _).mul (fps.differentiableAt)).div
      fp.differentiableAt (hfp_ne z hz)).differentiableWithinAt
  have hg_conj : ∀ z, g (starRingEnd ℂ z) = starRingEnd ℂ (g z) := by
    intro z
    simp only [g, map_div₀, map_mul, Complex.conj_ofReal, hfm_conj, hfms_conj]
  have hh_conj : ∀ z, h (starRingEnd ℂ z) = starRingEnd ℂ (h z) := by
    intro z
    simp only [h, map_div₀, map_mul, Complex.conj_ofReal, hfps_conj, hfp_conj]
  have hεm_norm : ‖(εm : ℂ)‖ = 1 := norm_ofReal_eq_one_of_sq_eq_one hεm_sq
  have hεp_norm : ‖(εp : ℂ)‖ = 1 := norm_ofReal_eq_one_of_sq_eq_one hεp_sq
  have hg_le1 : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖g z‖ ≤ 1 := by
    intro z hz
    have hzR : z ∈ Metric.ball (0 : ℂ) R₀ := by
      simp only [Metric.mem_ball, dist_zero_right]; linarith only [hz, hR₀_gt1]
    have hne : ‖fms.eval z‖ ≠ 0 := norm_ne_zero_iff.mpr (hfms_ne z hzR)
    simp only [g, norm_div, norm_mul, hεm_norm, one_mul]
    exact (div_le_one (lt_of_le_of_ne (norm_nonneg _) hne.symm)).mpr
      (prod_blaschke_le_of_lt_one hSm_conj (fun r hr => (Multiset.mem_filter.mp hr).2) hz)
  have hh_le1 : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖h z‖ ≤ 1 := by
    intro z hz
    have hzR : z ∈ Metric.ball (0 : ℂ) R₀ := by
      simp only [Metric.mem_ball, dist_zero_right]; linarith only [hz, hR₀_gt1]
    have hne : ‖fp.eval z‖ ≠ 0 := norm_ne_zero_iff.mpr (hfp_ne z hzR)
    simp only [h, norm_div, norm_mul, hεp_norm, one_mul]
    exact (div_le_one (lt_of_le_of_ne (norm_nonneg _) hne.symm)).mpr
      (prod_blaschke_le_of_gt_one hSp_conj (fun r hr => (Multiset.mem_filter.mp hr).2) hz)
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
  set U : Set ℂ := Metric.ball 0 R₀ ∩ {z | ‖(d : ℂ) * g z‖ < 1 ∧ ‖(d : ℂ) * h z‖ < 1}
  have hUopen : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hcont_g : ContinuousAt (fun w => ‖(d : ℂ) * g w‖) z :=
      (continuous_norm.continuousAt).comp
        (continuousAt_const.mul (hg_diff.continuousOn.continuousAt
          (Metric.isOpen_ball.mem_nhds hz.1)))
    have hcont_h : ContinuousAt (fun w => ‖(d : ℂ) * h w‖) z :=
      (continuous_norm.continuousAt).comp
        (continuousAt_const.mul (hh_diff.continuousOn.continuousAt
          (Metric.isOpen_ball.mem_nhds hz.1)))
    have h1 : Metric.ball (0 : ℂ) R₀ ∈ nhds z := Metric.isOpen_ball.mem_nhds hz.1
    have h2 : {w | ‖(d : ℂ) * g w‖ < 1} ∈ nhds z := hcont_g.preimage_mem_nhds (Iio_mem_nhds hz.2.1)
    have h3 : {w | ‖(d : ℂ) * h w‖ < 1} ∈ nhds z := hcont_h.preimage_mem_nhds (Iio_mem_nhds hz.2.2)
    filter_upwards [h1, h2, h3] with w hw1 hw2 hw3
    exact ⟨hw1, hw2, hw3⟩
  have hUsub : Metric.closedBall (0 : ℂ) 1 ⊆ U := by
    intro z hz
    simp only [Metric.mem_closedBall, dist_zero_right] at hz
    refine ⟨by simp only [Metric.mem_ball, dist_zero_right]; linarith only [hz, hR₀_gt1], ?_, ?_⟩
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd_pos.le]
      nlinarith only [hd_pos, hd_lt1, hg_le1 z hz]
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd_pos.le]
      nlinarith only [hd_pos, hd_lt1, hh_le1 z hz]
  obtain ⟨R₁, hR₁_gt1, hR₁_le, hR₁_sub⟩ := exists_radius_of_open_nhds_closedBall hR₀_gt1 hUopen hUsub
  have hball_sub : Metric.ball (0 : ℂ) R₁ ⊆ Metric.ball 0 R₀ := Metric.ball_subset_ball hR₁_le
  have hden_g : ∀ z ∈ Metric.ball (0 : ℂ) R₁, 1 - (d : ℂ) * g z ≠ 0 := by
    intro z hz h0
    have h1 : ‖(d : ℂ) * g z‖ = 1 := by
      have : (d : ℂ) * g z = 1 := (sub_eq_zero.mp h0).symm
      rw [this, norm_one]
    linarith only [h1, (hR₁_sub hz).2.1]
  have hden_h : ∀ z ∈ Metric.ball (0 : ℂ) R₁, 1 - (d : ℂ) * h z ≠ 0 := by
    intro z hz h0
    have h1 : ‖(d : ℂ) * h z‖ = 1 := by
      have : (d : ℂ) * h z = 1 := (sub_eq_zero.mp h0).symm
      rw [this, norm_one]
    linarith only [h1, (hR₁_sub hz).2.2]
  set g₁ : ℂ → ℂ := fun z => (g z - (d : ℂ)) / (1 - (d : ℂ) * g z)
  set h₁ : ℂ → ℂ := fun z => (h z - (d : ℂ)) / (1 - (d : ℂ) * h z)
  have hg1_diff : DifferentiableOn ℂ g₁ (Metric.ball 0 R₁) := by
    intro z hz
    have hgd := (hg_diff.mono hball_sub).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    exact ((hgd.sub (differentiableAt_const _)).div
      ((differentiableAt_const _).sub ((differentiableAt_const _).mul hgd))
      (hden_g z hz)).differentiableWithinAt
  have hh1_diff : DifferentiableOn ℂ h₁ (Metric.ball 0 R₁) := by
    intro z hz
    have hhd := (hh_diff.mono hball_sub).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    exact ((hhd.sub (differentiableAt_const _)).div
      ((differentiableAt_const _).sub ((differentiableAt_const _).mul hhd))
      (hden_h z hz)).differentiableWithinAt
  have hg1_conj : ∀ z, g₁ (starRingEnd ℂ z) = starRingEnd ℂ (g₁ z) := by
    intro z
    simp only [g₁, map_div₀, map_sub, map_one, map_mul, Complex.conj_ofReal, hg_conj]
  have hh1_conj : ∀ z, h₁ (starRingEnd ℂ z) = starRingEnd ℂ (h₁ z) := by
    intro z
    simp only [h₁, map_div₀, map_sub, map_one, map_mul, Complex.conj_ofReal, hh_conj]
  have hg1_eq1 : ∀ z : ℂ, ‖z‖ = 1 → ‖g₁ z‖ = 1 := fun z hz =>
    mobius_norm_eq_one hd_pos hd_lt1 (hg_eq1 z hz)
  have hh1_eq1 : ∀ z : ℂ, ‖z‖ = 1 → ‖h₁ z‖ = 1 := fun z hz =>
    mobius_norm_eq_one hd_pos hd_lt1 (hh_eq1 z hz)
  obtain ⟨ha_cast, _, ha_orth⟩ := taylor_orthogonality_of_unit_circle hR₁_gt1
    (hg_diff.mono hball_sub) (fun z _ => hg_conj z) hg_eq1
  obtain ⟨hb_cast, _, hb_orth⟩ := taylor_orthogonality_of_unit_circle hR₁_gt1
    (hh_diff.mono hball_sub) (fun z _ => hh_conj z) hh_eq1
  obtain ⟨hα_cast, _, hα_orth⟩ := taylor_orthogonality_of_unit_circle hR₁_gt1
    hg1_diff (fun z _ => hg1_conj z) hg1_eq1
  obtain ⟨hβ_cast, _, hβ_orth⟩ := taylor_orthogonality_of_unit_circle hR₁_gt1
    hh1_diff (fun z _ => hh1_conj z) hh1_eq1
  set a : ℕ → ℝ := fun n => (iteratedDeriv n g 0 / (n.factorial : ℂ)).re
  set b : ℕ → ℝ := fun n => (iteratedDeriv n h 0 / (n.factorial : ℂ)).re
  set α : ℕ → ℝ := fun n => (iteratedDeriv n g₁ 0 / (n.factorial : ℂ)).re
  set β : ℕ → ℝ := fun n => (iteratedDeriv n h₁ 0 / (n.factorial : ℂ)).re
  have hg0 : g 0 = (d : ℂ) := by
    simp only [g, hfm_0_val, hfms_0, div_one]
    push_cast
    have : εm * (εm * d) = d := by linear_combination d * hεm_sq
    exact_mod_cast this
  have hh0 : h 0 = (d : ℂ) := by
    simp only [h, hfps_0, mul_one, hfp_0_val]
    have hne : ((εp * M : ℝ) : ℂ) ≠ 0 := by
      intro h0
      have h0' : εp * M = 0 := Complex.ofReal_eq_zero.mp h0
      have hM0 : M = 0 := by linear_combination εp * h0' - M * hεp_sq
      linarith only [hM, hM0]
    rw [div_eq_iff hne]
    push_cast
    have : εp = d * (εp * M) := by linear_combination -εp * hdM
    exact_mod_cast this
  have ha0 : a 0 = d := by
    simp only [a, iteratedDeriv_zero, hg0, Nat.factorial_zero, Nat.cast_one, div_one,
      Complex.ofReal_re]
  have hb0 : b 0 = d := by
    simp only [b, iteratedDeriv_zero, hh0, Nat.factorial_zero, Nat.cast_one, div_one,
      Complex.ofReal_re]
  have hα0 : α 0 = 0 := by
    simp only [α, iteratedDeriv_zero, g₁, hg0, sub_self, zero_div, Nat.factorial_zero,
      Nat.cast_one, div_one, Complex.zero_re]
  have hβ0 : β 0 = 0 := by
    simp only [β, iteratedDeriv_zero, h₁, hh0, sub_self, zero_div, Nat.factorial_zero,
      Nat.cast_one, div_one, Complex.zero_re]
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
        _ = PowerSeries.C (f.coeff 0) * (f : PowerSeries ℤ) * ((f.reverse : PowerSeries ℤ) * inv_fr) := by
            simp only [C_ps]; ring
        _ = PowerSeries.C (f.coeff 0) * (f : PowerSeries ℤ) := by rw [hfr_mul_inv, mul_one]
    have hpoly : f.reverse = C (f.coeff 0) * f := by
      apply Polynomial.ext
      intro n
      have hcn := congr_arg (PowerSeries.coeff n) hmul
      rw [Polynomial.coeff_coe, PowerSeries.coeff_C_mul, Polynomial.coeff_coe] at hcn
      rw [Polynomial.coeff_C_mul]
      exact hcn
    rcases hc0 with h1' | hm1'
    · rw [h1', map_one, one_mul] at hpoly; exact hf' hpoly
    · rw [hm1', map_neg, map_one, neg_one_mul] at hpoly; exact hf'' hpoly
  have htoCPS_a : toCPS g = PowerSeries.map (algebraMap ℝ ℂ) (PowerSeries.mk a) := by
    ext n; simp [toCPS, PowerSeries.coeff_map, ha_cast n]
  have htoCPS_b : toCPS h = PowerSeries.map (algebraMap ℝ ℂ) (PowerSeries.mk b) := by
    ext n; simp [toCPS, PowerSeries.coeff_map, hb_cast n]
  have htoCPS_α : toCPS g₁ = PowerSeries.map (algebraMap ℝ ℂ) (PowerSeries.mk α) := by
    ext n; simp [toCPS, PowerSeries.coeff_map, hα_cast n]
  have htoCPS_β : toCPS h₁ = PowerSeries.map (algebraMap ℝ ℂ) (PowerSeries.mk β) := by
    ext n; simp [toCPS, PowerSeries.coeff_map, hβ_cast n]
  have hR₁_pos : 0 < R₁ := by linarith only [hR₁_gt1]
  have hfg_eqOn : Set.EqOn (fun z => (f.reverse.map (algebraMap ℤ ℂ)).eval z * g z)
      (fun z => ((ε : ℂ) * fc.eval z) * h z) (Metric.ball 0 R₁) := by
    intro z hz
    have hzR0 := hball_sub hz
    have hfms0 := hfms_ne z hzR0
    have hfp0 := hfp_ne z hzR0
    rw [hfrc_prod, hfc_prod]
    simp only [g, h, Polynomial.eval_mul]
    have hεeq : (ε : ℂ) * (εp : ℂ) = (εm : ℂ) := by
      simp [εm]
    field_simp [hfms0, hfp0]
    linear_combination fm.eval z * fps.eval z * hεeq.symm
  have hps_gh_C : PowerSeries.map (algebraMap ℤ ℂ) (f.reverse : PowerSeries ℤ) * toCPS g =
      PowerSeries.C (ε : ℂ) * PowerSeries.map (algebraMap ℤ ℂ) (f : PowerSeries ℤ) * toCPS h := by
    have h1 := toCPS_congr hR₁_pos hfg_eqOn
    have hdiff_fr : DifferentiableOn ℂ (fun z => (f.reverse.map (algebraMap ℤ ℂ)).eval z) (Metric.ball 0 R₁) :=
      (f.reverse.map (algebraMap ℤ ℂ)).differentiable.differentiableOn
    have hdiff_fc : DifferentiableOn ℂ (fun z => fc.eval z) (Metric.ball 0 R₁) :=
      fc.differentiable.differentiableOn
    have hdiff_efc : DifferentiableOn ℂ (fun z => (ε : ℂ) * fc.eval z) (Metric.ball 0 R₁) :=
      (differentiableOn_const _).mul hdiff_fc
    rw [toCPS_mul hR₁_pos hdiff_fr (hg_diff.mono hball_sub),
      toCPS_mul hR₁_pos hdiff_efc (hh_diff.mono hball_sub),
      toCPS_mul hR₁_pos (differentiableOn_const _) hdiff_fc,
      toCPS_const, toCPS_eval_poly, toCPS_eval_poly] at h1
    have hmap_poly : ∀ p : ℤ[X], ((p.map (algebraMap ℤ ℂ) : ℂ[X]) : PowerSeries ℂ) =
        PowerSeries.map (algebraMap ℤ ℂ) (p : PowerSeries ℤ) := by
      intro p; ext n; simp [Polynomial.coeff_coe, PowerSeries.coeff_map]
    simpa [fc, hmap_poly] using h1
  have hmap_inj : Function.Injective (PowerSeries.map (algebraMap ℝ ℂ)) := by
    intro x y hxy
    ext n
    have hcn := congr_arg (PowerSeries.coeff n) hxy
    simp only [PowerSeries.coeff_map] at hcn
    exact Complex.ofReal_injective hcn
  have hcomp_ZC : PowerSeries.map (algebraMap ℝ ℂ) (PowerSeries.map (algebraMap ℤ ℝ) C_ps) =
      PowerSeries.map (algebraMap ℤ ℂ) C_ps := by
    ext n; simp [PowerSeries.coeff_map]
  have hG_eq_CH : PowerSeries.mk a =
      PowerSeries.map (algebraMap ℤ ℝ) C_ps * PowerSeries.mk b := by
    apply hmap_inj
    rw [map_mul, hcomp_ZC, ← htoCPS_a, ← htoCPS_b]
    have hmul_inv : PowerSeries.map (algebraMap ℤ ℂ) (f.reverse : PowerSeries ℤ) *
        PowerSeries.map (algebraMap ℤ ℂ) inv_fr = 1 := by
      rw [← map_mul, hfr_mul_inv, map_one]
    have hC_map : PowerSeries.map (algebraMap ℤ ℂ) C_ps =
        PowerSeries.C (ε : ℂ) * PowerSeries.map (algebraMap ℤ ℂ) (f : PowerSeries ℤ) *
          PowerSeries.map (algebraMap ℤ ℂ) inv_fr := by
      simp only [C_ps, map_mul, PowerSeries.map_C, ε]
      simp
    calc toCPS g = (PowerSeries.map (algebraMap ℤ ℂ) (f.reverse : PowerSeries ℤ) *
          PowerSeries.map (algebraMap ℤ ℂ) inv_fr) * toCPS g := by rw [hmul_inv, one_mul]
      _ = PowerSeries.map (algebraMap ℤ ℂ) inv_fr *
          (PowerSeries.map (algebraMap ℤ ℂ) (f.reverse : PowerSeries ℤ) * toCPS g) := by ring
      _ = PowerSeries.map (algebraMap ℤ ℂ) inv_fr *
          (PowerSeries.C (ε : ℂ) * PowerSeries.map (algebraMap ℤ ℂ) (f : PowerSeries ℤ) * toCPS h) := by
          rw [hps_gh_C]
      _ = PowerSeries.map (algebraMap ℤ ℂ) C_ps * toCPS h := by rw [hC_map]; ring
  have hg1_eqOn : Set.EqOn (fun z => (1 - (d : ℂ) * g z) * g₁ z)
      (fun z => g z - (d : ℂ)) (Metric.ball 0 R₁) := by
    intro z hz
    simp only [g₁]
    exact mul_div_cancel₀ _ (hden_g z hz)
  have hh1_eqOn : Set.EqOn (fun z => (1 - (d : ℂ) * h z) * h₁ z)
      (fun z => h z - (d : ℂ)) (Metric.ball 0 R₁) := by
    intro z hz
    simp only [h₁]
    exact mul_div_cancel₀ _ (hden_h z hz)
  have hG_G1 : (1 - PowerSeries.C d * PowerSeries.mk a) * PowerSeries.mk α =
      PowerSeries.mk a - PowerSeries.C d := by
    apply hmap_inj
    have h1 := toCPS_congr hR₁_pos hg1_eqOn
    have hgd : DifferentiableOn ℂ g (Metric.ball 0 R₁) := hg_diff.mono hball_sub
    have hdg : DifferentiableOn ℂ (fun z => (d : ℂ) * g z) (Metric.ball 0 R₁) :=
      (differentiableOn_const _).mul hgd
    have h1dg : DifferentiableOn ℂ (fun z => 1 - (d : ℂ) * g z) (Metric.ball 0 R₁) :=
      (differentiableOn_const _).sub hdg
    rw [toCPS_mul hR₁_pos h1dg hg1_diff,
      toCPS_sub hR₁_pos (differentiableOn_const _) hdg,
      toCPS_mul hR₁_pos (differentiableOn_const _) hgd,
      toCPS_sub hR₁_pos hgd (differentiableOn_const _),
      toCPS_const, toCPS_const, htoCPS_a, htoCPS_α] at h1
    simpa [PowerSeries.map_C] using h1
  have hH_H1 : (1 - PowerSeries.C d * PowerSeries.mk b) * PowerSeries.mk β =
      PowerSeries.mk b - PowerSeries.C d := by
    apply hmap_inj
    have h1 := toCPS_congr hR₁_pos hh1_eqOn
    have hhd : DifferentiableOn ℂ h (Metric.ball 0 R₁) := hh_diff.mono hball_sub
    have hdh : DifferentiableOn ℂ (fun z => (d : ℂ) * h z) (Metric.ball 0 R₁) :=
      (differentiableOn_const _).mul hhd
    have h1dh : DifferentiableOn ℂ (fun z => 1 - (d : ℂ) * h z) (Metric.ball 0 R₁) :=
      (differentiableOn_const _).sub hdh
    rw [toCPS_mul hR₁_pos h1dh hh1_diff,
      toCPS_sub hR₁_pos (differentiableOn_const _) hdh,
      toCPS_mul hR₁_pos (differentiableOn_const _) hhd,
      toCPS_sub hR₁_pos hhd (differentiableOn_const _),
      toCPS_const, toCPS_const, htoCPS_b, htoCPS_β] at h1
    simpa [PowerSeries.map_C] using h1
  have hG1_H1_eq : PowerSeries.C (1 - d ^ 2) * (PowerSeries.mk α - PowerSeries.mk β) =
      (PowerSeries.map (algebraMap ℤ ℝ) C_ps - 1) *
        (PowerSeries.C d + PowerSeries.mk β) *
        (1 + PowerSeries.C d * PowerSeries.mk α) := by
    have hG_rel : PowerSeries.mk a * (1 + PowerSeries.C d * PowerSeries.mk α) =
        PowerSeries.C d + PowerSeries.mk α := by
      linear_combination -hG_G1
    have hH_rel : PowerSeries.mk b * (1 + PowerSeries.C d * PowerSeries.mk β) =
        PowerSeries.C d + PowerSeries.mk β := by
      linear_combination -hH_H1
    have hC1d2 : PowerSeries.C (1 - d ^ 2) = 1 - PowerSeries.C d ^ 2 := by
      simp [map_sub, map_pow]
    rw [hC1d2]
    linear_combination
      -(1 + PowerSeries.C d * PowerSeries.mk β) * hG_rel +
      (1 + PowerSeries.C d * PowerSeries.mk α) * hH_rel +
      (1 + PowerSeries.C d * PowerSeries.mk α) * (1 + PowerSeries.C d * PowerSeries.mk β) * hG_eq_CH +
      (PowerSeries.map (algebraMap ℤ ℝ) C_ps - 1) * (1 + PowerSeries.C d * PowerSeries.mk α) * hH_rel
  exact ⟨a, b, α, β, C_ps, ha_orth, hb_orth, hα_orth, hβ_orth,
    ha0, hb0, hα0, hβ0, hC_cc, hC_ne1, hG_eq_CH, hG1_H1_eq⟩

/- ### Section 5: Orthogonality Inequalities and Case A / Case B Algebra -/

private lemma hasSum_sq_of_orth {a : ℕ → ℝ}
    (ha : ∀ m : ℕ, HasSum (fun n => a n * a (n + m)) (if m = 0 then 1 else 0)) :
    HasSum (fun n => a n ^ 2) 1 := by
  simpa [sq] using ha 0

private lemma finset_sum_sq_le_one {a : ℕ → ℝ}
    (ha : ∀ m : ℕ, HasSum (fun n => a n * a (n + m)) (if m = 0 then 1 else 0))
    (s : Finset ℕ) : ∑ n ∈ s, a n ^ 2 ≤ 1 :=
  sum_le_hasSum s (fun n _ => sq_nonneg (a n)) (hasSum_sq_of_orth ha)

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
    have hB0 : B = 0 := by
      have h0 : HasSum (fun n => f n * g n) 0 := by
        simp [hg0]
      exact hfg.unique h0
    rw [hB0]; norm_num
  · have hCpos : 0 < C := lt_of_le_of_ne hC0 (Ne.symm hCzero)
    have hcomb : HasSum (fun n => (C * f n - B * g n) ^ 2)
        (C ^ 2 * A - 2 * C * B * B + B ^ 2 * C) := by
      have h1 : HasSum (fun n => C ^ 2 * f n ^ 2) (C ^ 2 * A) := hf.mul_left (C ^ 2)
      have h2 : HasSum (fun n => (-2 * C * B) * (f n * g n)) ((-2 * C * B) * B) :=
        hfg.mul_left (-2 * C * B)
      have h3 : HasSum (fun n => B ^ 2 * g n ^ 2) (B ^ 2 * C) := hg.mul_left (B ^ 2)
      have h123 := (h1.add h2).add h3
      have hfun : (fun n => C ^ 2 * f n ^ 2 + (-2 * C * B) * (f n * g n) + B ^ 2 * g n ^ 2) =
          (fun n => (C * f n - B * g n) ^ 2) := by ext n; ring
      have hval : C ^ 2 * A + (-2 * C * B) * B + B ^ 2 * C =
          C ^ 2 * A - 2 * C * B * B + B ^ 2 * C := by ring
      rwa [hfun, hval] at h123
    have hnn : 0 ≤ C ^ 2 * A - 2 * C * B * B + B ^ 2 * C :=
      hcomb.nonneg fun n => sq_nonneg _
    have hfac : C * (A * C - B ^ 2) = C ^ 2 * A - 2 * C * B * B + B ^ 2 * C := by ring
    nlinarith only [hCpos, hnn, hfac]

private lemma hasSum_shift_sq {a : ℕ → ℝ}
    (ha : ∀ m : ℕ, HasSum (fun n => a n * a (n + m)) (if m = 0 then 1 else 0)) (j : ℕ) :
    HasSum (fun n => (if j ≤ n then a (n - j) else 0) ^ 2) 1 := by
  rw [← hasSum_nat_add_iff' j]
  have hzero : ∑ n ∈ Finset.range j, (if j ≤ n then a (n - j) else 0) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun n hn => ?_
    have hlt : ¬ j ≤ n := not_le.mpr (Finset.mem_range.mp hn)
    simp [hlt]
  rw [hzero, sub_zero]
  have hfun : (fun n : ℕ => (if j ≤ n + j then a (n + j - j) else 0) ^ 2) =
      (fun n => a n ^ 2) := by
    ext n; simp
  rw [hfun]
  exact hasSum_sq_of_orth ha

private lemma hasSum_shift_mul {a : ℕ → ℝ}
    (ha : ∀ m : ℕ, HasSum (fun n => a n * a (n + m)) (if m = 0 then 1 else 0))
    {j₁ j₂ : ℕ} (hj : j₁ < j₂) :
    HasSum (fun n => (if j₁ ≤ n then a (n - j₁) else 0) * (if j₂ ≤ n then a (n - j₂) else 0)) 0 := by
  rw [← hasSum_nat_add_iff' j₂]
  have hzero : ∑ n ∈ Finset.range j₂,
      (if j₁ ≤ n then a (n - j₁) else 0) * (if j₂ ≤ n then a (n - j₂) else 0) = 0 := by
    refine Finset.sum_eq_zero fun n hn => ?_
    have hlt : ¬ j₂ ≤ n := not_le.mpr (Finset.mem_range.mp hn)
    simp [hlt]
  rw [hzero, sub_zero]
  have hmne : j₂ - j₁ ≠ 0 := by omega
  have horth := ha (j₂ - j₁)
  rw [if_neg hmne] at horth
  have hfun : (fun n : ℕ => (if j₁ ≤ n + j₂ then a (n + j₂ - j₁) else 0) *
      (if j₂ ≤ n + j₂ then a (n + j₂ - j₂) else 0)) =
      (fun n => a n * a (n + (j₂ - j₁))) := by
    ext n
    have h1 : j₁ ≤ n + j₂ := by omega
    have h2 : j₂ ≤ n + j₂ := Nat.le_add_left j₂ n
    have hsub : n + j₂ - j₁ = n + (j₂ - j₁) := by omega
    simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel, hsub, mul_comm]
  rw [hfun]
  exact horth

private lemma three_term_bessel {a : ℕ → ℝ}
    (ha : ∀ m : ℕ, HasSum (fun n => a n * a (n + m)) (if m = 0 then 1 else 0))
    {k : ℕ} (hk : 1 ≤ k) (u₀ u₁ u₂ : ℝ) :
    (u₀ * a 0) ^ 2 + (u₀ * a k + u₁ * a 0) ^ 2 +
      (u₀ * a (2 * k) + u₁ * a k + u₂ * a 0) ^ 2 ≤ u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2 := by
  set s0 : ℕ → ℝ := fun n => if 0 ≤ n then a (n - 0) else 0
  set s1 : ℕ → ℝ := fun n => if k ≤ n then a (n - k) else 0
  set s2 : ℕ → ℝ := fun n => if 2 * k ≤ n then a (n - 2 * k) else 0
  have hs0 : HasSum (fun n => s0 n ^ 2) 1 := hasSum_shift_sq ha 0
  have hs1 : HasSum (fun n => s1 n ^ 2) 1 := hasSum_shift_sq ha k
  have hs2 : HasSum (fun n => s2 n ^ 2) 1 := hasSum_shift_sq ha (2 * k)
  have h01 : HasSum (fun n => s0 n * s1 n) 0 := hasSum_shift_mul ha (by omega)
  have h02 : HasSum (fun n => s0 n * s2 n) 0 := hasSum_shift_mul ha (by omega)
  have h12 : HasSum (fun n => s1 n * s2 n) 0 := hasSum_shift_mul ha (by omega)
  have htot : HasSum (fun n => (u₀ * s0 n + u₁ * s1 n + u₂ * s2 n) ^ 2)
      (u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2) := by
    have hA := ((hs0.mul_left (u₀ ^ 2)).add (hs1.mul_left (u₁ ^ 2))).add (hs2.mul_left (u₂ ^ 2))
    have hB := ((h01.mul_left (2 * u₀ * u₁)).add (h02.mul_left (2 * u₀ * u₂))).add
      (h12.mul_left (2 * u₁ * u₂))
    have hAB := hA.add hB
    have hfun : (fun n => u₀ ^ 2 * s0 n ^ 2 + u₁ ^ 2 * s1 n ^ 2 + u₂ ^ 2 * s2 n ^ 2 +
        (2 * u₀ * u₁ * (s0 n * s1 n) + 2 * u₀ * u₂ * (s0 n * s2 n) +
          2 * u₁ * u₂ * (s1 n * s2 n))) =
        (fun n => (u₀ * s0 n + u₁ * s1 n + u₂ * s2 n) ^ 2) := by ext n; ring
    have hval : u₀ ^ 2 * 1 + u₁ ^ 2 * 1 + u₂ ^ 2 * 1 +
        (2 * u₀ * u₁ * 0 + 2 * u₀ * u₂ * 0 + 2 * u₁ * u₂ * 0) =
        u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2 := by ring
    rwa [hfun, hval] at hAB
  have hle := sum_le_hasSum ({0, k, 2 * k} : Finset ℕ) (fun n _ => sq_nonneg _) htot
  have hne01 : (0 : ℕ) ≠ k := by omega
  have hne02 : (0 : ℕ) ≠ 2 * k := by omega
  have hne12 : k ≠ 2 * k := by omega
  rw [Finset.sum_insert (by simp [hne01, hne02]),
    Finset.sum_insert (by simp [hne12]), Finset.sum_singleton] at hle
  have hv0 : u₀ * s0 0 + u₁ * s1 0 + u₂ * s2 0 = u₀ * a 0 := by
    have h1 : ¬ k ≤ 0 := by omega
    have h2 : ¬ 2 * k ≤ 0 := by omega
    simp [s0, s1, s2, h1, h2]
  have hvk : u₀ * s0 k + u₁ * s1 k + u₂ * s2 k = u₀ * a k + u₁ * a 0 := by
    have h2 : ¬ 2 * k ≤ k := by omega
    simp [s0, s1, s2, h2]
  have hv2k : u₀ * s0 (2 * k) + u₁ * s1 (2 * k) + u₂ * s2 (2 * k) =
      u₀ * a (2 * k) + u₁ * a k + u₂ * a 0 := by
    have h1 : k ≤ 2 * k := by omega
    have hsub : 2 * k - k = k := by omega
    simp [s0, s1, s2, h1, hsub]
  rw [hv0, hvk, hv2k] at hle
  linarith only [hle]

private lemma abs_coeff_le_one_sub_sq {a : ℕ → ℝ}
    (ha : ∀ m : ℕ, HasSum (fun n => a n * a (n + m)) (if m = 0 then 1 else 0))
    {k : ℕ} (hk : 1 ≤ k) : |a k| ≤ 1 - a 0 ^ 2 := by
  have h0le : a 0 ^ 2 ≤ 1 := by simpa using finset_sum_sq_le_one ha {0}
  by_cases h1 : 1 - a 0 ^ 2 = 0
  · have hpair : a 0 ^ 2 + a k ^ 2 ≤ 1 := by
      have hne : (0 : ℕ) ≠ k := by omega
      have h := finset_sum_sq_le_one ha {0, k}
      rw [Finset.sum_pair hne] at h
      exact h
    have hak0 : a k = 0 := by nlinarith only [h1, hpair]
    rw [hak0, abs_zero, h1]
  · have hpos : 0 < 1 - a 0 ^ 2 := lt_of_le_of_ne (by linarith only [h0le]) (Ne.symm h1)
    have hb := three_term_bessel ha hk (1 - a 0 ^ 2) (a 0 * a k) 0
    have hfac : (1 - a 0 ^ 2) * ((1 - a 0 ^ 2) ^ 2 - a k ^ 2) =
        ((1 - a 0 ^ 2) ^ 2 + (a 0 * a k) ^ 2 + 0 ^ 2) -
          (((1 - a 0 ^ 2) * a 0) ^ 2 + ((1 - a 0 ^ 2) * a k + (a 0 * a k) * a 0) ^ 2) := by ring
    have hsq : a k ^ 2 ≤ (1 - a 0 ^ 2) ^ 2 := by
      have h3 : 0 ≤ ((1 - a 0 ^ 2) * a (2 * k) + (a 0 * a k) * a k + 0 * a 0) ^ 2 := sq_nonneg _
      nlinarith only [hb, hfac, hpos, h3]
    exact abs_le_of_sq_le_sq hsq hpos.le

private lemma schur_upper_2k {a : ℕ → ℝ}
    (ha : ∀ m : ℕ, HasSum (fun n => a n * a (n + m)) (if m = 0 then 1 else 0))
    {k : ℕ} (hk : 1 ≤ k) (hd0 : 0 < a 0) (hd1 : a 0 < 1) :
    (1 - a 0) * a (2 * k) ≤ (1 - a 0) * (1 - a 0 ^ 2) - a k ^ 2 := by
  set d := a 0
  have h2k := abs_coeff_le_one_sub_sq ha (by omega : 1 ≤ 2 * k)
  have hb := three_term_bessel ha hk (1 - d) (a k) (d * (1 - d))
  have hfac :
      ((1 - d) ^ 2 + a k ^ 2 + (d * (1 - d)) ^ 2) -
        (((1 - d) * d) ^ 2 + ((1 - d) * a k + a k * d) ^ 2 +
          ((1 - d) * a (2 * k) + a k * a k + d * (1 - d) * d) ^ 2) =
      ((1 - d) * (1 - d ^ 2) - a k ^ 2 - (1 - d) * a (2 * k)) *
        ((1 - d) * (1 + d ^ 2) + a k ^ 2 + (1 - d) * a (2 * k)) := by ring
  have hpos2 : 0 < (1 - d) * (1 + d ^ 2) + a k ^ 2 + (1 - d) * a (2 * k) := by
    have hlow : -(1 - d ^ 2) ≤ a (2 * k) := (abs_le.mp h2k).1
    have h1 : 0 < (1 - d) * (1 + d ^ 2 + a (2 * k)) :=
      mul_pos (by linarith only [hd1]) (by nlinarith only [hd0, hlow])
    nlinarith only [h1, sq_nonneg (a k)]
  have hprod : 0 ≤ ((1 - d) * (1 - d ^ 2) - a k ^ 2 - (1 - d) * a (2 * k)) *
      ((1 - d) * (1 + d ^ 2) + a k ^ 2 + (1 - d) * a (2 * k)) := by
    linarith only [hb, hfac]
  nlinarith only [hpos2, hprod]

private lemma schur_lower_2k {a : ℕ → ℝ}
    (ha : ∀ m : ℕ, HasSum (fun n => a n * a (n + m)) (if m = 0 then 1 else 0))
    {k : ℕ} (hk : 1 ≤ k) (hd0 : 0 < a 0) :
    -(1 + a 0) * a (2 * k) ≤ (1 + a 0) * (1 - a 0 ^ 2) - a k ^ 2 := by
  set d := a 0
  have h2k := abs_coeff_le_one_sub_sq ha (by omega : 1 ≤ 2 * k)
  have hb := three_term_bessel ha hk (1 + d) (-a k) (-d * (1 + d))
  have hfac :
      ((1 + d) ^ 2 + (-a k) ^ 2 + (-d * (1 + d)) ^ 2) -
        (((1 + d) * d) ^ 2 + ((1 + d) * a k + (-a k) * d) ^ 2 +
          ((1 + d) * a (2 * k) + (-a k) * a k + (-d * (1 + d)) * d) ^ 2) =
      ((1 + d) * (1 - d ^ 2) - a k ^ 2 + (1 + d) * a (2 * k)) *
        ((1 + d) * (1 + d ^ 2) + a k ^ 2 - (1 + d) * a (2 * k)) := by ring
  have hpos2 : 0 < (1 + d) * (1 + d ^ 2) + a k ^ 2 - (1 + d) * a (2 * k) := by
    have hhi : a (2 * k) ≤ 1 - d ^ 2 := (abs_le.mp h2k).2
    have h1 : 0 < (1 + d) * (1 + d ^ 2 - a (2 * k)) :=
      mul_pos (by linarith only [hd0]) (by nlinarith only [hd0, hhi])
    nlinarith only [h1, sq_nonneg (a k)]
  have hprod : 0 ≤ ((1 + d) * (1 - d ^ 2) - a k ^ 2 + (1 + d) * a (2 * k)) *
      ((1 + d) * (1 + d ^ 2) + a k ^ 2 - (1 + d) * a (2 * k)) := by
    linarith only [hb, hfac]
  nlinarith only [hpos2, hprod]

private lemma hasSum_sub_finset {f : ℕ → ℝ} {S : ℝ} (hf : HasSum f S) (s : Finset ℕ) :
    HasSum (fun n => if n ∈ s then 0 else f n) (S - ∑ n ∈ s, f n) := by
  have hfin : HasSum (fun n => if n ∈ s then f n else 0) (∑ n ∈ s, f n) := by
    rw [HasSum]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop s] with t ht
    rw [← Finset.sum_subset ht]
    · refine Finset.sum_congr rfl fun n hn => by simp [hn]
    · intro n _ hns; simp [hns]
  have hsub := hf.sub hfin
  have hfun : (fun n => f n - if n ∈ s then f n else 0) =
      (fun n => if n ∈ s then 0 else f n) := by
    ext n; split_ifs <;> ring
  rwa [hfun] at hsub

private lemma orthog_bound_II {α : ℕ → ℝ}
    (hα : ∀ m : ℕ, HasSum (fun n => α n * α (n + m)) (if m = 0 then 1 else 0))
    (hα0 : α 0 = 0) {r k : ℕ} (hr : 1 ≤ r) (hrk : r < k) :
    let R := ∑ j ∈ Finset.Icc 1 r, α j ^ 2
    α k ^ 2 * (α (k + r) + α (k - r)) ^ 2 ≤
      (1 - α k ^ 2) * (1 - R - α k ^ 2 - α (k + r) ^ 2) := by
  intro R
  set exc : Finset ℕ := {0, k - r, k}
  have h0kr : (0 : ℕ) ≠ k - r := by omega
  have h0k : (0 : ℕ) ≠ k := by omega
  have hkrk : k - r ≠ k := by omega
  set f : ℕ → ℝ := fun n => if n ∈ exc then 0 else α n
  set g : ℕ → ℝ := fun n => if n ∈ exc then 0 else α (n + r)
  have hf_sq : HasSum (fun n => f n ^ 2) (1 - α (k - r) ^ 2 - α k ^ 2) := by
    have h := hasSum_sub_finset (hasSum_sq_of_orth hα) exc
    have hsum : ∑ n ∈ exc, α n ^ 2 = α (k - r) ^ 2 + α k ^ 2 := by
      simp only [exc]
      rw [Finset.sum_insert (by simp [h0kr, h0k]), Finset.sum_insert (by simp [hkrk]),
        Finset.sum_singleton, hα0, sq, mul_zero, zero_add]
    rw [hsum] at h
    convert h using 1
    · ext n; simp only [f]; split_ifs <;> ring
    · ring
  have hfg : HasSum (fun n => f n * g n) (-(α k * (α (k + r) + α (k - r)))) := by
    have hrne : r ≠ 0 := by omega
    have horth := hα r
    rw [if_neg hrne] at horth
    have h := hasSum_sub_finset horth exc
    have hsum : ∑ n ∈ exc, α n * α (n + r) = α (k - r) * α k + α k * α (k + r) := by
      simp only [exc]
      rw [Finset.sum_insert (by simp [h0kr, h0k]), Finset.sum_insert (by simp [hkrk]),
        Finset.sum_singleton, hα0, zero_mul, zero_add, Nat.sub_add_cancel (by omega : r ≤ k)]
    rw [hsum] at h
    convert h using 1
    · ext n; simp only [f, g]; split_ifs <;> ring
    · ring
  have hg_sq : HasSum (fun n => g n ^ 2) (1 - R - α k ^ 2 - α (k + r) ^ 2) := by
    have hshift : HasSum (fun n => α (n + r) ^ 2) (1 - ∑ j ∈ Finset.range r, α j ^ 2) :=
      (hasSum_nat_add_iff' r).mpr (hasSum_sq_of_orth hα)
    have h := hasSum_sub_finset hshift exc
    have hsum : ∑ n ∈ exc, α (n + r) ^ 2 = α r ^ 2 + α k ^ 2 + α (k + r) ^ 2 := by
      simp only [exc]
      rw [Finset.sum_insert (by simp [h0kr, h0k]), Finset.sum_insert (by simp [hkrk]),
        Finset.sum_singleton, zero_add, Nat.sub_add_cancel (by omega : r ≤ k)]
      ring
    have hR : ∑ j ∈ Finset.range r, α j ^ 2 + α r ^ 2 = R := by
      have h1 : Finset.range (r + 1) = insert 0 (Finset.Icc 1 r) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [← Finset.sum_range_succ, h1, Finset.sum_insert (by simp), hα0, sq, mul_zero, zero_add]
    rw [hsum] at h
    convert h using 1
    · ext n; simp only [g]; split_ifs <;> ring
    · linarith only [hR]
  have hcs := hasSum_cauchy_schwarz hf_sq hfg hg_sq
  have h1 : (-(α k * (α (k + r) + α (k - r)))) ^ 2 = α k ^ 2 * (α (k + r) + α (k - r)) ^ 2 := by
    ring
  rw [h1] at hcs
  have hnn2 : 0 ≤ 1 - R - α k ^ 2 - α (k + r) ^ 2 := hg_sq.nonneg fun n => sq_nonneg (g n)
  nlinarith only [hcs, hnn2, sq_nonneg (α (k - r))]

private lemma orthog_bound_III {α : ℕ → ℝ}
    (hα : ∀ m : ℕ, HasSum (fun n => α n * α (n + m)) (if m = 0 then 1 else 0))
    (hα0 : α 0 = 0) {r k : ℕ} (hr : 1 ≤ r) (hrk : r < k) :
    α r ^ 2 * α k ^ 2 ≤ 2 * (1 - α r ^ 2 - α k ^ 2) := by
  set m : ℕ := k - r
  have hm : 1 ≤ m := by omega
  set exc : Finset ℕ := {0, r, k}
  have h0r : (0 : ℕ) ≠ r := by omega
  have h0k : (0 : ℕ) ≠ k := by omega
  have hrk' : r ≠ k := by omega
  set f : ℕ → ℝ := fun n => if n ∈ exc then 0 else α n
  set g : ℕ → ℝ := fun n => if n ∈ exc then 0 else α (n + m)
  have hf_sq : HasSum (fun n => f n ^ 2) (1 - α r ^ 2 - α k ^ 2) := by
    have h := hasSum_sub_finset (hasSum_sq_of_orth hα) exc
    have hsum : ∑ n ∈ exc, α n ^ 2 = α r ^ 2 + α k ^ 2 := by
      simp only [exc]
      rw [Finset.sum_insert (by simp [h0r, h0k]), Finset.sum_insert (by simp [hrk']),
        Finset.sum_singleton, hα0, sq, mul_zero, zero_add]
    rw [hsum] at h
    convert h using 1
    · ext n; simp only [f]; split_ifs <;> ring
    · ring
  have hfg : HasSum (fun n => f n * g n) (-(α r * α k + α k * α (k + m))) := by
    have hmne : m ≠ 0 := by omega
    have horth := hα m
    rw [if_neg hmne] at horth
    have h := hasSum_sub_finset horth exc
    have hrm : r + m = k := by omega
    have hsum : ∑ n ∈ exc, α n * α (n + m) = α r * α k + α k * α (k + m) := by
      simp only [exc]
      rw [Finset.sum_insert (by simp [h0r, h0k]), Finset.sum_insert (by simp [hrk']),
        Finset.sum_singleton, hα0, zero_mul, zero_add, hrm]
    rw [hsum] at h
    convert h using 1
    · ext n; simp only [f, g]; split_ifs <;> ring
    · ring
  have hg_sq : HasSum (fun n => g n ^ 2)
      (1 - ∑ j ∈ Finset.range m, α j ^ 2 - α m ^ 2 - α k ^ 2 - α (k + m) ^ 2) := by
    have hshift : HasSum (fun n => α (n + m) ^ 2) (1 - ∑ j ∈ Finset.range m, α j ^ 2) :=
      (hasSum_nat_add_iff' m).mpr (hasSum_sq_of_orth hα)
    have h := hasSum_sub_finset hshift exc
    have hrm : r + m = k := by omega
    have hsum : ∑ n ∈ exc, α (n + m) ^ 2 = α m ^ 2 + α k ^ 2 + α (k + m) ^ 2 := by
      simp only [exc]
      rw [Finset.sum_insert (by simp [h0r, h0k]), Finset.sum_insert (by simp [hrk']),
        Finset.sum_singleton, zero_add, hrm]
      ring
    rw [hsum] at h
    convert h using 1
    · ext n; simp only [g]; split_ifs <;> ring
    · ring
  have hcs := hasSum_cauchy_schwarz hf_sq hfg hg_sq
  have hrem_nn : 0 ≤ 1 - α r ^ 2 - α k ^ 2 := hf_sq.nonneg fun n => sq_nonneg (f n)
  have hsum_range_nn : 0 ≤ ∑ j ∈ Finset.range m, α j ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg (α j)
  have hg_le : 1 - ∑ j ∈ Finset.range m, α j ^ 2 - α m ^ 2 - α k ^ 2 - α (k + m) ^ 2 ≤
      1 - α k ^ 2 := by
    nlinarith only [hsum_range_nn, sq_nonneg (α m), sq_nonneg (α (k + m))]
  have hcs' : (α r * α k + α k * α (k + m)) ^ 2 ≤ (1 - α r ^ 2 - α k ^ 2) * (1 - α k ^ 2) := by
    have hsq1 : (-(α r * α k + α k * α (k + m))) ^ 2 = (α r * α k + α k * α (k + m)) ^ 2 := by
      ring
    rw [hsq1] at hcs
    exact le_trans hcs (mul_le_mul_of_nonneg_left hg_le hrem_nn)
  -- Also α (k + m)^2 ≤ 1 - α r ^ 2 - α k ^ 2 since {r, k, k + m} are distinct
  have h3le : α r ^ 2 + α k ^ 2 + α (k + m) ^ 2 ≤ 1 := by
    have hne1 : r ≠ k + m := by omega
    have hnot2 : k ∉ ({k + m} : Finset ℕ) := by simp only [Finset.mem_singleton]; omega
    have h := finset_sum_sq_le_one hα {r, k, k + m}
    rw [Finset.sum_insert (by simp [hrk', hne1]), Finset.sum_insert hnot2,
      Finset.sum_singleton] at h
    linarith only [h]
  have hkm_le : α (k + m) ^ 2 ≤ 1 - α r ^ 2 - α k ^ 2 := by linarith only [h3le]
  -- Now (a + b)^2 ≤ 2*(a^2 + b^2):
  -- |α r * α k|^2 = | (α r * α k + α k * α (k + m)) - α k * α (k + m) |^2
  -- ≤ 2 * (α r * α k + α k * α (k + m))^2 + 2 * (α k * α (k + m))^2
  -- ≤ 2 * (1 - α r^2 - α k^2) * (1 - α k^2) + 2 * α k^2 * (1 - α r^2 - α k^2)
  -- = 2 * (1 - α r^2 - α k^2) !!
  -- WHOA! Even NO square roots at all — just (x - y)^2 ≤ 2*x^2 + 2*y^2!!
  have htri : α r ^ 2 * α k ^ 2 ≤
      2 * (α r * α k + α k * α (k + m)) ^ 2 + 2 * (α k ^ 2 * α (k + m) ^ 2) := by
    nlinarith only [sq_nonneg (α r * α k + 2 * α k * α (k + m))]
  have hprod2 : α k ^ 2 * α (k + m) ^ 2 ≤ α k ^ 2 * (1 - α r ^ 2 - α k ^ 2) :=
    mul_le_mul_of_nonneg_left hkm_le (sq_nonneg (α k))
  nlinarith only [htri, hcs', hprod2]

/- ### Section 5b: Pure Real Algebra for Case A and Case B -/

private lemma case_A_algebra_core {d u v : ℝ} (hd0 : 0 < d)
    (hdiff : u - v = d) (hv_lo : -(1 - d ^ 2) ≤ v)
    (hineq : (1 - d ^ 2) * u + (1 + d) * u ^ 2 + (1 - d) * v ^ 2 ≤ 2 * (1 - d ^ 2) ^ 2) :
    d ^ 3 + d ^ 2 ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hu_lo : d ^ 2 + d - 1 ≤ u := by linarith only [hdiff, hv_lo]
  have hd2d1 : 0 < d ^ 2 + d - 1 := by
    by_cases hd1 : d < 1
    · nlinarith only [hgt, hd0, hd1]
    · push Not at hd1; nlinarith only [hd1]
  have h1 : 2 * u ^ 2 + (1 - d) ^ 2 * u + d ^ 2 * (1 - d) ≤ 2 * (1 - d ^ 2) ^ 2 := by
    have hv_eq : v = u - d := by linarith only [hdiff]
    rw [hv_eq] at hineq
    linarith only [hineq]
  have hmono : 2 * (d ^ 2 + d - 1) ^ 2 + (1 - d) ^ 2 * (d ^ 2 + d - 1) + d ^ 2 * (1 - d) ≤
      2 * u ^ 2 + (1 - d) ^ 2 * u + d ^ 2 * (1 - d) := by
    have hdiff_u : 0 ≤ u - (d ^ 2 + d - 1) := by linarith only [hu_lo]
    have hsum_u : 0 < u + (d ^ 2 + d - 1) := by linarith only [hu_lo, hd2d1]
    have hsq_le : (d ^ 2 + d - 1) ^ 2 ≤ u ^ 2 := by nlinarith only [hdiff_u, hsum_u]
    nlinarith only [hsq_le, hdiff_u, sq_nonneg (1 - d)]
  have hcomb : 2 * (d ^ 2 + d - 1) ^ 2 + (1 - d) ^ 2 * (d ^ 2 + d - 1) + d ^ 2 * (1 - d) ≤
      2 * (1 - d ^ 2) ^ 2 := le_trans hmono h1
  have hfac : 2 * (1 - d ^ 2) ^ 2 -
      (2 * (d ^ 2 + d - 1) ^ 2 + (1 - d) ^ 2 * (d ^ 2 + d - 1) + d ^ 2 * (1 - d)) =
      (1 + d) * (1 - d ^ 2 - d ^ 3) := by ring
  nlinarith only [hcomb, hfac, hd0, hgt]

private lemma case_A_algebra {d ak bk a2k b2k : ℝ} {c2k : ℤ}
    (hd0 : 0 < d) (hd1 : d < 1)
    (hdiff1 : ak - bk = d) (hdiff2 : a2k - b2k = bk + (c2k : ℝ) * d)
    (hak : |ak| ≤ 1 - d ^ 2) (hbk : |bk| ≤ 1 - d ^ 2)
    (ha_hi : (1 - d) * a2k ≤ (1 - d) * (1 - d ^ 2) - ak ^ 2)
    (ha_lo : -(1 + d) * a2k ≤ (1 + d) * (1 - d ^ 2) - ak ^ 2)
    (hb_hi : (1 - d) * b2k ≤ (1 - d) * (1 - d ^ 2) - bk ^ 2)
    (hb_lo : -(1 + d) * b2k ≤ (1 + d) * (1 - d ^ 2) - bk ^ 2) :
    d ^ 3 + d ^ 2 ≤ 1 := by
  by_cases hc : 1 ≤ c2k
  · have hcR : (1 : ℝ) ≤ (c2k : ℝ) := by exact_mod_cast hc
    have hge : ak ≤ a2k - b2k := by nlinarith only [hdiff1, hdiff2, hcR, hd0]
    have h1 : (1 - d ^ 2) * (a2k - b2k) ≤
        2 * (1 - d ^ 2) ^ 2 - (1 + d) * ak ^ 2 - (1 - d) * bk ^ 2 := by
      have hm1 : (1 + d) * ((1 - d) * a2k) ≤ (1 + d) * ((1 - d) * (1 - d ^ 2) - ak ^ 2) :=
        mul_le_mul_of_nonneg_left ha_hi (by linarith only [hd0])
      have hm2 : (1 - d) * (-(1 + d) * b2k) ≤ (1 - d) * ((1 + d) * (1 - d ^ 2) - bk ^ 2) :=
        mul_le_mul_of_nonneg_left hb_lo (by linarith only [hd1])
      linarith only [hm1, hm2]
    have hineq : (1 - d ^ 2) * ak + (1 + d) * ak ^ 2 + (1 - d) * bk ^ 2 ≤ 2 * (1 - d ^ 2) ^ 2 := by
      have h1d2 : 0 < 1 - d ^ 2 := by nlinarith only [hd0, hd1]
      nlinarith only [h1, hge, h1d2]
    exact case_A_algebra_core hd0 hdiff1 (abs_le.mp hbk).1 hineq
  · have hc0 : c2k ≤ 0 := by omega
    have hcR : (c2k : ℝ) ≤ 0 := by exact_mod_cast hc0
    have hle : a2k - b2k ≤ bk := by nlinarith only [hdiff2, hcR, hd0]
    have h1 : (1 - d ^ 2) * (b2k - a2k) ≤
        2 * (1 - d ^ 2) ^ 2 - (1 + d) * bk ^ 2 - (1 - d) * ak ^ 2 := by
      have hm1 : (1 + d) * ((1 - d) * b2k) ≤ (1 + d) * ((1 - d) * (1 - d ^ 2) - bk ^ 2) :=
        mul_le_mul_of_nonneg_left hb_hi (by linarith only [hd0])
      have hm2 : (1 - d) * (-(1 + d) * a2k) ≤ (1 - d) * ((1 + d) * (1 - d ^ 2) - ak ^ 2) :=
        mul_le_mul_of_nonneg_left ha_lo (by linarith only [hd1])
      linarith only [hm1, hm2]
    have hineq : (1 - d ^ 2) * (-bk) + (1 + d) * (-bk) ^ 2 + (1 - d) * (-ak) ^ 2 ≤
        2 * (1 - d ^ 2) ^ 2 := by
      have h1d2 : 0 < 1 - d ^ 2 := by nlinarith only [hd0, hd1]
      nlinarith only [h1, hle, h1d2]
    have hdiff' : (-bk) - (-ak) = d := by linarith only [hdiff1]
    have hv_lo' : -(1 - d ^ 2) ≤ -ak := by linarith only [(abs_le.mp hak).2]
    exact case_A_algebra_core hd0 hdiff' hv_lo' hineq

private lemma case_B_poly_contra {d B p m R T2 : ℝ}
    (hd_lo : (1887 : ℝ) / 2500 < d) (hd_lt1 : d < 1)
    (hB_def : B * (1 - d ^ 2) = d) (hB_le2 : B ≤ 2)
    (hpm : p + m = B) (hmp : m ≤ p) (hp_le1 : p ≤ 1)
    (hT2_le_R : T2 ≤ R) (hR_le : R ≤ 1 - p ^ 2)
    (hT2_bound : T2 ≤ (8 : ℝ) / 11 * (1 - p ^ 2))
    (hineq : (5 : ℝ) / 4 * ((d - d * R - (1 + d ^ 2) * ((5 : ℝ) / 4 * T2 + 1 / 5) + d * T2) /
        (1 - d ^ 2)) - 1 / 32 ≤
      ((5 : ℝ) / 4 * (1 - p ^ 2) - R) / p + ((5 : ℝ) / 4 * (1 - m ^ 2) - R) / m) :
    False := by
  have h1d2_pos : 0 < 1 - d ^ 2 := by nlinarith only [hd_lo, hd_lt1]
  set u : ℝ := d - 1887 / 2500
  have hu_pos : 0 < u := by simp only [u]; linarith only [hd_lo]
  have hd_eq : d = 1887 / 2500 + u := by simp only [u]; ring
  have hd_hi : d < 4 / 5 := by
    by_contra h
    push Not at h
    have h1 : 2 * d ^ 2 + d ≤ 2 := by nlinarith only [hB_def, hB_le2, h1d2_pos]
    nlinarith only [h, h1]
  -- Prove w = B - 8771/5000 - 8 * u > 0
  set w : ℝ := B - 8771 / 5000 - 8 * u
  have hw_pos : 0 < w := by
    have hnum : (1 - d ^ 2) * w =
        (254899 / 31250000000 : ℝ) + (1287029 / 6250000 : ℝ) * u +
          (13831 / 1000 : ℝ) * u ^ 2 + 8 * u ^ 3 := by
      have h1 : (1 - d ^ 2) * w = d - (8771 / 5000 + 8 * u) * (1 - d ^ 2) := by
        simp only [w]; linear_combination hB_def
      rw [h1, hd_eq]; ring
    have hpos : 0 < (1 - d ^ 2) * w := by rw [hnum]; positivity
    nlinarith only [h1d2_pos, hpos]
  have hB_eq : B = 8771 / 5000 + 8 * u + w := by simp only [w]; ring
  have hB_lo : (8771 : ℝ) / 5000 < B := by linarith only [hu_pos, hw_pos, hB_eq]
  have hp_lo : (8771 : ℝ) / 10000 < p := by linarith only [hpm, hmp, hB_lo]
  have hm_lo : (3 : ℝ) / 4 < m := by linarith only [hpm, hp_le1, hB_lo]
  have hp_pos : 0 < p := by linarith only [hp_lo]
  have hm_pos : 0 < m := by linarith only [hm_lo]
  set δ : ℝ := p - B / 2
  have hδ_nn : 0 ≤ δ := by simp only [δ]; linarith only [hpm, hmp]
  have hδ_hi : δ ≤ 1 / 8 := by simp only [δ]; linarith only [hp_le1, hB_lo]
  have hp_eq : p = B / 2 + δ := by simp only [δ]; ring
  have hm_eq : m = B / 2 - δ := by simp only [δ]; linarith only [hpm]
  -- Clear denominators: 1408 * p * m * (1 - d^2) > 0
  have hden_pos : 0 < 1408 * p * m * (1 - d ^ 2) := by positivity
  -- Rewrite hineq with cleared denominators: E(R, T2) ≥ 0
  have hclear : 0 ≤ 1408 * p * m * (1 - d ^ 2) *
      (((5 : ℝ) / 4 * (1 - p ^ 2) - R) / p + ((5 : ℝ) / 4 * (1 - m ^ 2) - R) / m -
        ((5 : ℝ) / 4 * ((d - d * R - (1 + d ^ 2) * ((5 : ℝ) / 4 * T2 + 1 / 5) + d * T2) /
          (1 - d ^ 2)) - 1 / 32)) :=
    mul_nonneg hden_pos.le (by linarith only [hineq])
  have hclear_simp :
      1408 * p * m * (1 - d ^ 2) *
        (((5 : ℝ) / 4 * (1 - p ^ 2) - R) / p + ((5 : ℝ) / 4 * (1 - m ^ 2) - R) / m -
          ((5 : ℝ) / 4 * ((d - d * R - (1 + d ^ 2) * ((5 : ℝ) / 4 * T2 + 1 / 5) + d * T2) /
            (1 - d ^ 2)) - 1 / 32)) =
      1408 * (1 - d ^ 2) * (m * ((5 : ℝ) / 4 * (1 - p ^ 2) - R) +
          p * ((5 : ℝ) / 4 * (1 - m ^ 2) - R)) -
        1760 * p * m * (d - d * R - (1 + d ^ 2) * ((5 : ℝ) / 4 * T2 + 1 / 5) + d * T2) +
        44 * p * m * (1 - d ^ 2) := by
    field_simp [hp_pos.ne', hm_pos.ne', h1d2_pos.ne']
    ring
  rw [hclear_simp] at hclear
  -- Split on whether coeff of R is ≤ 0 (i.e. 5 * p * m ≤ 4) or ≥ 0
  -- Note coeff of R is: -1408 * (1 - d^2) * (p + m) + 1760 * p * m * d = 352 * d * (5 * p * m - 4)!
  have hcoeffR : -1408 * (1 - d ^ 2) * (m + p) + 1760 * p * m * d =
      352 * d * (5 * p * m - 4) := by
    linear_combination -1408 * (1 - d ^ 2) * hpm - 1408 * hB_def
  -- And coeff of T2 is: 1760 * p * m * (5/4 * (1 + d^2) - d) = 440 * p * m * (5 * d^2 - 4 * d + 5) > 0!
  have hcoeffT2_pos : 0 < 440 * p * m * (5 * d ^ 2 - 4 * d + 5) := by
    have hq : 0 < 5 * d ^ 2 - 4 * d + 5 := by nlinarith only [sq_nonneg (d - 2 / 5)]
    positivity
  by_cases h5pm : 5 * p * m ≤ 4
  · -- Case 1: coeff of R ≤ 0, so replace R by T2 (since T2 ≤ R), then replace T2 by 8/11 * (1 - p^2)
    have hR_le_T2 :
        1408 * (1 - d ^ 2) * (m * ((5 : ℝ) / 4 * (1 - p ^ 2) - R) +
            p * ((5 : ℝ) / 4 * (1 - m ^ 2) - R)) -
          1760 * p * m * (d - d * R - (1 + d ^ 2) * ((5 : ℝ) / 4 * T2 + 1 / 5) + d * T2) +
          44 * p * m * (1 - d ^ 2) ≤
        1408 * (1 - d ^ 2) * (m * ((5 : ℝ) / 4 * (1 - p ^ 2) - T2) +
            p * ((5 : ℝ) / 4 * (1 - m ^ 2) - T2)) -
          1760 * p * m * (d - d * T2 - (1 + d ^ 2) * ((5 : ℝ) / 4 * T2 + 1 / 5) + d * T2) +
          44 * p * m * (1 - d ^ 2) := by
      have hdiff_R :
          (1408 * (1 - d ^ 2) * (m * ((5 : ℝ) / 4 * (1 - p ^ 2) - R) +
              p * ((5 : ℝ) / 4 * (1 - m ^ 2) - R)) -
            1760 * p * m * (d - d * R - (1 + d ^ 2) * ((5 : ℝ) / 4 * T2 + 1 / 5) + d * T2) +
            44 * p * m * (1 - d ^ 2)) -
          (1408 * (1 - d ^ 2) * (m * ((5 : ℝ) / 4 * (1 - p ^ 2) - T2) +
              p * ((5 : ℝ) / 4 * (1 - m ^ 2) - T2)) -
            1760 * p * m * (d - d * T2 - (1 + d ^ 2) * ((5 : ℝ) / 4 * T2 + 1 / 5) + d * T2) +
            44 * p * m * (1 - d ^ 2)) =
          (R - T2) * (352 * d * (5 * p * m - 4)) := by
        linear_combination (R - T2) * hcoeffR
      have hnp : (R - T2) * (352 * d * (5 * p * m - 4)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith only [hT2_le_R])
          (by nlinarith only [hd_lo, h5pm])
      linarith only [hdiff_R, hnp]
    -- Now coeff of T2 in the R=T2 expression is:
    -- 352 * d * (5*p*m - 4) + 440 * p * m * (5*d^2 - 4*d + 5) = 2200 * p * m * (1 + d^2) - 1408 * d > 0!
    have hT2_step :
        1408 * (1 - d ^ 2) * (m * ((5 : ℝ) / 4 * (1 - p ^ 2) - T2) +
            p * ((5 : ℝ) / 4 * (1 - m ^ 2) - T2)) -
          1760 * p * m * (d - d * T2 - (1 + d ^ 2) * ((5 : ℝ) / 4 * T2 + 1 / 5) + d * T2) +
          44 * p * m * (1 - d ^ 2) ≤
        1408 * (1 - d ^ 2) * (m * ((5 : ℝ) / 4 * (1 - p ^ 2) - (8 : ℝ) / 11 * (1 - p ^ 2)) +
            p * ((5 : ℝ) / 4 * (1 - m ^ 2) - (8 : ℝ) / 11 * (1 - p ^ 2))) -
          1760 * p * m * (d - d * ((8 : ℝ) / 11 * (1 - p ^ 2)) -
            (1 + d ^ 2) * ((5 : ℝ) / 4 * ((8 : ℝ) / 11 * (1 - p ^ 2)) + 1 / 5) +
            d * ((8 : ℝ) / 11 * (1 - p ^ 2))) +
          44 * p * m * (1 - d ^ 2) := by
      have hdiff_T :
          (1408 * (1 - d ^ 2) * (m * ((5 : ℝ) / 4 * (1 - p ^ 2) - (8 : ℝ) / 11 * (1 - p ^ 2)) +
              p * ((5 : ℝ) / 4 * (1 - m ^ 2) - (8 : ℝ) / 11 * (1 - p ^ 2))) -
            1760 * p * m * (d - d * ((8 : ℝ) / 11 * (1 - p ^ 2)) -
              (1 + d ^ 2) * ((5 : ℝ) / 4 * ((8 : ℝ) / 11 * (1 - p ^ 2)) + 1 / 5) +
              d * ((8 : ℝ) / 11 * (1 - p ^ 2))) +
            44 * p * m * (1 - d ^ 2)) -
          (1408 * (1 - d ^ 2) * (m * ((5 : ℝ) / 4 * (1 - p ^ 2) - T2) +
              p * ((5 : ℝ) / 4 * (1 - m ^ 2) - T2)) -
            1760 * p * m * (d - d * T2 - (1 + d ^ 2) * ((5 : ℝ) / 4 * T2 + 1 / 5) + d * T2) +
            44 * p * m * (1 - d ^ 2)) =
          ((8 : ℝ) / 11 * (1 - p ^ 2) - T2) * (2200 * p * m * (1 + d ^ 2) - 1408 * d) := by
        linear_combination ((8 : ℝ) / 11 * (1 - p ^ 2) - T2) * (-1408 * (1 - d ^ 2) * hpm - 1408 * hB_def)
      have hpm_lo : (65 : ℝ) / 100 < p * m := by nlinarith only [hp_lo, hm_lo]
      have hc_pos : 0 < 2200 * p * m * (1 + d ^ 2) - 1408 * d := by
        nlinarith only [hpm_lo, hd_lo, hd_hi]
      have hnn : 0 ≤ ((8 : ℝ) / 11 * (1 - p ^ 2) - T2) * (2200 * p * m * (1 + d ^ 2) - 1408 * d) :=
        mul_nonneg (by linarith only [hT2_bound]) hc_pos.le
      linarith only [hdiff_T, hnn]
    have hE_nn : 0 ≤
        1408 * (1 - d ^ 2) * (m * ((5 : ℝ) / 4 * (1 - p ^ 2) - (8 : ℝ) / 11 * (1 - p ^ 2)) +
            p * ((5 : ℝ) / 4 * (1 - m ^ 2) - (8 : ℝ) / 11 * (1 - p ^ 2))) -
          1760 * p * m * (d - d * ((8 : ℝ) / 11 * (1 - p ^ 2)) -
            (1 + d ^ 2) * ((5 : ℝ) / 4 * ((8 : ℝ) / 11 * (1 - p ^ 2)) + 1 / 5) +
            d * ((8 : ℝ) / 11 * (1 - p ^ 2))) +
          44 * p * m * (1 - d ^ 2) :=
      le_trans hclear (le_trans hR_le_T2 hT2_step)
    -- Expand in δ = p - B/2
    set Q1 : ℝ := 100 * B ^ 3 * d ^ 2 + 100 * B ^ 3 - 184 * B ^ 2 * d ^ 2 + 184 * B ^ 2 -
      477 * B * d ^ 2 + 440 * B * d - 499 * B + 736 * d ^ 2 - 736
    have hexpand1 :
        1408 * (1 - d ^ 2) * (m * ((5 : ℝ) / 4 * (1 - p ^ 2) - (8 : ℝ) / 11 * (1 - p ^ 2)) +
            p * ((5 : ℝ) / 4 * (1 - m ^ 2) - (8 : ℝ) / 11 * (1 - p ^ 2))) -
          1760 * p * m * (d - d * ((8 : ℝ) / 11 * (1 - p ^ 2)) -
            (1 + d ^ 2) * ((5 : ℝ) / 4 * ((8 : ℝ) / 11 * (1 - p ^ 2)) + 1 / 5) +
            d * ((8 : ℝ) / 11 * (1 - p ^ 2))) +
          44 * p * m * (1 - d ^ 2) =
        -B * Q1 + δ * (-16 * B ^ 2 * (25 * B * d ^ 2 + 25 * B + 64 * d ^ 2 - 64) +
          (-4 * (696 * B * d ^ 2 - 696 * B + 477 * d ^ 2 - 440 * d + 499)) * δ +
          (1600 * B * (d ^ 2 + 1)) * δ ^ 2 + (1600 * (d ^ 2 + 1)) * δ ^ 3) := by
      rw [hp_eq, hm_eq]
      simp only [Q1]
      ring
    have hQ1_pos : 0 < Q1 := by
      have hQ1_eq : Q1 =
          (37616977220743659 / 7812500000000000 : ℝ) +
          (2012861463765787 / 1562500000000 : ℝ) * w +
          (282891689897 / 312500000 : ℝ) * w ^ 2 +
          (9810769 / 62500 : ℝ) * w ^ 3 +
          (17008975166486653 / 1562500000000 : ℝ) * u +
          (4569709378053 / 312500000 : ℝ) * u * w +
          (267750687 / 62500 : ℝ) * u * w ^ 2 +
          (3774 / 25 : ℝ) * u * w ^ 3 +
          (589211860599 / 10000000 : ℝ) * u ^ 2 +
          (9551528299 / 250000 : ℝ) * u ^ 2 * w +
          (39653 / 10 : ℝ) * u ^ 2 * w ^ 2 +
          (100 : ℝ) * u ^ 2 * w ^ 3 +
          (3495063179 / 31250 : ℝ) * u ^ 3 +
          (861512 / 25 : ℝ) * u ^ 3 * w +
          (2400 : ℝ) * u ^ 3 * w ^ 2 +
          (2479904 / 25 : ℝ) * u ^ 4 +
          (19200 : ℝ) * u ^ 4 * w +
          (51200 : ℝ) * u ^ 5 := by
        simp only [Q1]; rw [hd_eq, hB_eq]; ring
      rw [hQ1_eq]; positivity
    have hδ_neg :
        -16 * B ^ 2 * (25 * B * d ^ 2 + 25 * B + 64 * d ^ 2 - 64) +
          (-4 * (696 * B * d ^ 2 - 696 * B + 477 * d ^ 2 - 440 * d + 499)) * δ +
          (1600 * B * (d ^ 2 + 1)) * δ ^ 2 + (1600 * (d ^ 2 + 1)) * δ ^ 3 ≤ 0 := by
      have hc1 : -16 * B ^ 2 * (25 * B * d ^ 2 + 25 * B + 64 * d ^ 2 - 64) ≤ -1500 := by
        have hB2 : 3 ≤ B ^ 2 := by nlinarith only [hB_lo]
        have hin : 40 ≤ 25 * B * d ^ 2 + 25 * B + 64 * d ^ 2 - 64 := by
          have hd2 : (56 : ℝ) / 100 ≤ d ^ 2 := by nlinarith only [hd_lo]
          nlinarith only [hB_lo, hd2]
        nlinarith only [hB2, hin]
      have hc2 : -4 * (696 * B * d ^ 2 - 696 * B + 477 * d ^ 2 - 440 * d + 499) ≤ 600 := by
        have h1 : 696 * B * d ^ 2 - 696 * B = -696 * d := by linear_combination -696 * hB_def
        rw [h1]
        nlinarith only [hd_lo, hd_hi]
      have hc3 : 1600 * B * (d ^ 2 + 1) ≤ 6400 := by nlinarith only [hB_lo, hB_le2, hd_lo, hd_hi]
      have hc4 : 1600 * (d ^ 2 + 1) ≤ 3200 := by nlinarith only [hd_lo, hd_hi]
      have hδ2_nn : 0 ≤ δ ^ 2 := sq_nonneg δ
      have hδ2 : δ ^ 2 ≤ 1 / 64 := by nlinarith only [hδ_nn, hδ_hi]
      have hδ3_nn : 0 ≤ δ ^ 3 := pow_nonneg hδ_nn 3
      have hδ3 : δ ^ 3 ≤ 1 / 512 := by nlinarith only [hδ_nn, hδ_hi, hδ2]
      have ht2 : (-4 * (696 * B * d ^ 2 - 696 * B + 477 * d ^ 2 - 440 * d + 499)) * δ ≤ 600 * (1 / 8) :=
        le_trans (mul_le_mul_of_nonneg_right hc2 hδ_nn) (by linarith only [hδ_hi])
      have ht3 : (1600 * B * (d ^ 2 + 1)) * δ ^ 2 ≤ 6400 * (1 / 64) :=
        le_trans (mul_le_mul_of_nonneg_right hc3 hδ2_nn) (by linarith only [hδ2])
      have ht4 : (1600 * (d ^ 2 + 1)) * δ ^ 3 ≤ 3200 * (1 / 512) :=
        le_trans (mul_le_mul_of_nonneg_right hc4 hδ3_nn) (by linarith only [hδ3])
      linarith only [hc1, ht2, ht3, ht4]
    have hBQ1 : 0 < B * Q1 := mul_pos (by linarith only [hB_lo]) hQ1_pos
    have hδ_prod : δ * (-16 * B ^ 2 * (25 * B * d ^ 2 + 25 * B + 64 * d ^ 2 - 64) +
        (-4 * (696 * B * d ^ 2 - 696 * B + 477 * d ^ 2 - 440 * d + 499)) * δ +
        (1600 * B * (d ^ 2 + 1)) * δ ^ 2 + (1600 * (d ^ 2 + 1)) * δ ^ 3) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hδ_nn hδ_neg
    linarith only [hE_nn, hexpand1, hBQ1, hδ_prod]
  · -- Case 2: 5 * p * m > 4, so coeff of R > 0: replace R by 1 - p^2 and T2 by 8/11 * (1 - p^2)
    push Not at h5pm
    have hR_step :
        1408 * (1 - d ^ 2) * (m * ((5 : ℝ) / 4 * (1 - p ^ 2) - R) +
            p * ((5 : ℝ) / 4 * (1 - m ^ 2) - R)) -
          1760 * p * m * (d - d * R - (1 + d ^ 2) * ((5 : ℝ) / 4 * T2 + 1 / 5) + d * T2) +
          44 * p * m * (1 - d ^ 2) ≤
        1408 * (1 - d ^ 2) * (m * ((5 : ℝ) / 4 * (1 - p ^ 2) - (1 - p ^ 2)) +
            p * ((5 : ℝ) / 4 * (1 - m ^ 2) - (1 - p ^ 2))) -
          1760 * p * m * (d - d * (1 - p ^ 2) - (1 + d ^ 2) * ((5 : ℝ) / 4 * T2 + 1 / 5) + d * T2) +
          44 * p * m * (1 - d ^ 2) := by
      have hdiff_R :
          (1408 * (1 - d ^ 2) * (m * ((5 : ℝ) / 4 * (1 - p ^ 2) - (1 - p ^ 2)) +
              p * ((5 : ℝ) / 4 * (1 - m ^ 2) - (1 - p ^ 2))) -
            1760 * p * m * (d - d * (1 - p ^ 2) - (1 + d ^ 2) * ((5 : ℝ) / 4 * T2 + 1 / 5) + d * T2) +
            44 * p * m * (1 - d ^ 2)) -
          (1408 * (1 - d ^ 2) * (m * ((5 : ℝ) / 4 * (1 - p ^ 2) - R) +
              p * ((5 : ℝ) / 4 * (1 - m ^ 2) - R)) -
            1760 * p * m * (d - d * R - (1 + d ^ 2) * ((5 : ℝ) / 4 * T2 + 1 / 5) + d * T2) +
            44 * p * m * (1 - d ^ 2)) =
          (1 - p ^ 2 - R) * (352 * d * (5 * p * m - 4)) := by
        linear_combination (1 - p ^ 2 - R) * hcoeffR
      have hnn : 0 ≤ (1 - p ^ 2 - R) * (352 * d * (5 * p * m - 4)) :=
        mul_nonneg (by linarith only [hR_le]) (by nlinarith only [hd_lo, h5pm])
      linarith only [hdiff_R, hnn]
    have hT2_step :
        1408 * (1 - d ^ 2) * (m * ((5 : ℝ) / 4 * (1 - p ^ 2) - (1 - p ^ 2)) +
            p * ((5 : ℝ) / 4 * (1 - m ^ 2) - (1 - p ^ 2))) -
          1760 * p * m * (d - d * (1 - p ^ 2) - (1 + d ^ 2) * ((5 : ℝ) / 4 * T2 + 1 / 5) + d * T2) +
          44 * p * m * (1 - d ^ 2) ≤
        1408 * (1 - d ^ 2) * (m * ((5 : ℝ) / 4 * (1 - p ^ 2) - (1 - p ^ 2)) +
            p * ((5 : ℝ) / 4 * (1 - m ^ 2) - (1 - p ^ 2))) -
          1760 * p * m * (d - d * (1 - p ^ 2) -
            (1 + d ^ 2) * ((5 : ℝ) / 4 * ((8 : ℝ) / 11 * (1 - p ^ 2)) + 1 / 5) +
            d * ((8 : ℝ) / 11 * (1 - p ^ 2))) +
          44 * p * m * (1 - d ^ 2) := by
      have hdiff_T :
          (1408 * (1 - d ^ 2) * (m * ((5 : ℝ) / 4 * (1 - p ^ 2) - (1 - p ^ 2)) +
              p * ((5 : ℝ) / 4 * (1 - m ^ 2) - (1 - p ^ 2))) -
            1760 * p * m * (d - d * (1 - p ^ 2) -
              (1 + d ^ 2) * ((5 : ℝ) / 4 * ((8 : ℝ) / 11 * (1 - p ^ 2)) + 1 / 5) +
              d * ((8 : ℝ) / 11 * (1 - p ^ 2))) +
            44 * p * m * (1 - d ^ 2)) -
          (1408 * (1 - d ^ 2) * (m * ((5 : ℝ) / 4 * (1 - p ^ 2) - (1 - p ^ 2)) +
              p * ((5 : ℝ) / 4 * (1 - m ^ 2) - (1 - p ^ 2))) -
            1760 * p * m * (d - d * (1 - p ^ 2) - (1 + d ^ 2) * ((5 : ℝ) / 4 * T2 + 1 / 5) + d * T2) +
            44 * p * m * (1 - d ^ 2)) =
          ((8 : ℝ) / 11 * (1 - p ^ 2) - T2) * (440 * p * m * (5 * d ^ 2 - 4 * d + 5)) := by ring
      have hnn : 0 ≤ ((8 : ℝ) / 11 * (1 - p ^ 2) - T2) * (440 * p * m * (5 * d ^ 2 - 4 * d + 5)) :=
        mul_nonneg (by linarith only [hT2_bound]) hcoeffT2_pos.le
      linarith only [hdiff_T, hnn]
    have hE_nn : 0 ≤
        1408 * (1 - d ^ 2) * (m * ((5 : ℝ) / 4 * (1 - p ^ 2) - (1 - p ^ 2)) +
            p * ((5 : ℝ) / 4 * (1 - m ^ 2) - (1 - p ^ 2))) -
          1760 * p * m * (d - d * (1 - p ^ 2) -
            (1 + d ^ 2) * ((5 : ℝ) / 4 * ((8 : ℝ) / 11 * (1 - p ^ 2)) + 1 / 5) +
            d * ((8 : ℝ) / 11 * (1 - p ^ 2))) +
          44 * p * m * (1 - d ^ 2) :=
      le_trans hclear (le_trans hR_step hT2_step)
    set Q2 : ℝ := 100 * B ^ 3 * d ^ 2 + 30 * B ^ 3 * d + 100 * B ^ 3 - 88 * B ^ 2 * d ^ 2 +
      88 * B ^ 2 - 477 * B * d ^ 2 + 320 * B * d - 499 * B + 352 * d ^ 2 - 352
    have hexpand2 :
        1408 * (1 - d ^ 2) * (m * ((5 : ℝ) / 4 * (1 - p ^ 2) - (1 - p ^ 2)) +
            p * ((5 : ℝ) / 4 * (1 - m ^ 2) - (1 - p ^ 2))) -
          1760 * p * m * (d - d * (1 - p ^ 2) -
            (1 + d ^ 2) * ((5 : ℝ) / 4 * ((8 : ℝ) / 11 * (1 - p ^ 2)) + 1 / 5) +
            d * ((8 : ℝ) / 11 * (1 - p ^ 2))) +
          44 * p * m * (1 - d ^ 2) =
        -B * Q2 + δ * (-8 * B ^ 2 * (50 * B * d ^ 2 + 15 * B * d + 50 * B + 176 * d ^ 2 - 176) +
          (-4 * (792 * B * d ^ 2 - 792 * B + 477 * d ^ 2 - 320 * d + 499)) * δ +
          (160 * B * (10 * d ^ 2 + 3 * d + 10)) * δ ^ 2 +
          (160 * (10 * d ^ 2 + 3 * d + 10)) * δ ^ 3) := by
      rw [hp_eq, hm_eq]
      simp only [Q2]
      ring
    have hQ2_pos : 0 < Q2 := by
      have hQ2_eq : Q2 =
          (49039893582630609 / 7812500000000000 : ℝ) +
          (1971526330671937 / 1562500000000 : ℝ) * w +
          (307222854347 / 312500000 : ℝ) * w ^ 2 +
          (11226019 / 62500 : ℝ) * w ^ 3 +
          (8196730300445789 / 781250000000 : ℝ) * u +
          (2583471587289 / 156250000 : ℝ) * u * w +
          (160320831 / 31250 : ℝ) * u * w ^ 2 +
          (4524 / 25 : ℝ) * u * w ^ 3 +
          (3456938083251 / 50000000 : ℝ) * u ^ 2 +
          (11933840299 / 250000 : ℝ) * u ^ 2 * w +
          (47813 / 10 : ℝ) * u ^ 2 * w ^ 2 +
          (100 : ℝ) * u ^ 2 * w ^ 3 +
          (4547167979 / 31250 : ℝ) * u ^ 3 +
          (1043912 / 25 : ℝ) * u ^ 3 * w +
          (2400 : ℝ) * u ^ 3 * w ^ 2 +
          (3017504 / 25 : ℝ) * u ^ 4 +
          (19200 : ℝ) * u ^ 4 * w +
          (51200 : ℝ) * u ^ 5 := by
        simp only [Q2]; rw [hd_eq, hB_eq]; ring
      rw [hQ2_eq]; positivity
    have hδ_neg :
        -8 * B ^ 2 * (50 * B * d ^ 2 + 15 * B * d + 50 * B + 176 * d ^ 2 - 176) +
          (-4 * (792 * B * d ^ 2 - 792 * B + 477 * d ^ 2 - 320 * d + 499)) * δ +
          (160 * B * (10 * d ^ 2 + 3 * d + 10)) * δ ^ 2 +
          (160 * (10 * d ^ 2 + 3 * d + 10)) * δ ^ 3 ≤ 0 := by
      have hc1 : -8 * B ^ 2 * (50 * B * d ^ 2 + 15 * B * d + 50 * B + 176 * d ^ 2 - 176) ≤ -1500 := by
        have hB2 : 3 ≤ B ^ 2 := by nlinarith only [hB_lo]
        have hin : 80 ≤ 50 * B * d ^ 2 + 15 * B * d + 50 * B + 176 * d ^ 2 - 176 := by
          have hd2 : (56 : ℝ) / 100 ≤ d ^ 2 := by nlinarith only [hd_lo]
          nlinarith only [hB_lo, hd_lo, hd2]
        nlinarith only [hB2, hin]
      have hc2 : -4 * (792 * B * d ^ 2 - 792 * B + 477 * d ^ 2 - 320 * d + 499) ≤ 600 := by
        have h1 : 792 * B * d ^ 2 - 792 * B = -792 * d := by linear_combination -792 * hB_def
        rw [h1]
        nlinarith only [hd_lo, hd_hi]
      have hc3 : 160 * B * (10 * d ^ 2 + 3 * d + 10) ≤ 6400 := by
        nlinarith only [hB_lo, hB_le2, hd_lo, hd_hi]
      have hc4 : 160 * (10 * d ^ 2 + 3 * d + 10) ≤ 3200 := by nlinarith only [hd_lo, hd_hi]
      have hδ2_nn : 0 ≤ δ ^ 2 := sq_nonneg δ
      have hδ2 : δ ^ 2 ≤ 1 / 64 := by nlinarith only [hδ_nn, hδ_hi]
      have hδ3_nn : 0 ≤ δ ^ 3 := pow_nonneg hδ_nn 3
      have hδ3 : δ ^ 3 ≤ 1 / 512 := by nlinarith only [hδ_nn, hδ_hi, hδ2]
      have ht2 : (-4 * (792 * B * d ^ 2 - 792 * B + 477 * d ^ 2 - 320 * d + 499)) * δ ≤ 600 * (1 / 8) :=
        le_trans (mul_le_mul_of_nonneg_right hc2 hδ_nn) (by linarith only [hδ_hi])
      have ht3 : (160 * B * (10 * d ^ 2 + 3 * d + 10)) * δ ^ 2 ≤ 6400 * (1 / 64) :=
        le_trans (mul_le_mul_of_nonneg_right hc3 hδ2_nn) (by linarith only [hδ2])
      have ht4 : (160 * (10 * d ^ 2 + 3 * d + 10)) * δ ^ 3 ≤ 3200 * (1 / 512) :=
        le_trans (mul_le_mul_of_nonneg_right hc4 hδ3_nn) (by linarith only [hδ3])
      linarith only [hc1, ht2, ht3, ht4]
    have hBQ2 : 0 < B * Q2 := mul_pos (by linarith only [hB_lo]) hQ2_pos
    have hδ_prod : δ * (-8 * B ^ 2 * (50 * B * d ^ 2 + 15 * B * d + 50 * B + 176 * d ^ 2 - 176) +
        (-4 * (792 * B * d ^ 2 - 792 * B + 477 * d ^ 2 - 320 * d + 499)) * δ +
        (160 * B * (10 * d ^ 2 + 3 * d + 10)) * δ ^ 2 +
        (160 * (10 * d ^ 2 + 3 * d + 10)) * δ ^ 3) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hδ_nn hδ_neg
    linarith only [hE_nn, hexpand2, hBQ2, hδ_prod]

private lemma case_B_algebra {d x y t w A E R q : ℝ} {cl : ℤ}
    (hd0 : 0 < d) (hd1 : d < 1) (hd_gt : 1 < d ^ 3 + d ^ 2) (hcl : cl ≠ 0)
    (hxy : x - y = d / (1 - d ^ 2))
    (hAE : A - E = ((cl : ℝ) * d + (1 + d ^ 2) * t + d * q) / (1 - d ^ 2))
    (ht2R : t ^ 2 ≤ R) (hq : |q| ≤ R - t ^ 2)
    (hRxA : R + x ^ 2 + A ^ 2 ≤ 1) (hRyE : R + y ^ 2 + E ^ 2 ≤ 1)
    (hIIx : x ^ 2 * (A + w) ^ 2 ≤ (1 - x ^ 2) * (1 - R - x ^ 2 - A ^ 2))
    (hIIy : y ^ 2 * (E + w) ^ 2 ≤ (1 - y ^ 2) * (1 - R - y ^ 2 - E ^ 2))
    (hIIIx : t ^ 2 * x ^ 2 ≤ 2 * (1 - t ^ 2 - x ^ 2))
    (hIIIy : t ^ 2 * y ^ 2 ≤ 2 * (1 - t ^ 2 - y ^ 2)) :
    False := by
  have h1d2_pos : 0 < 1 - d ^ 2 := by nlinarith only [hd0, hd1]
  have hd_lo : (1887 : ℝ) / 2500 < d := by
    by_contra h
    push Not at h
    have h1 : d ^ 3 + d ^ 2 ≤ (1887 / 2500 : ℝ) ^ 3 + (1887 / 2500 : ℝ) ^ 2 := by
      have hsq : d ^ 2 ≤ (1887 / 2500 : ℝ) ^ 2 := by nlinarith only [hd0, h]
      nlinarith only [hd0, h, hsq]
    have h2 : (1887 / 2500 : ℝ) ^ 3 + (1887 / 2500 : ℝ) ^ 2 < 1 := by norm_num
    linarith only [hd_gt, h1, h2]
  set B : ℝ := d / (1 - d ^ 2)
  have hB_def : B * (1 - d ^ 2) = d := div_mul_cancel₀ d h1d2_pos.ne'
  have hR_nn : 0 ≤ R := le_trans (sq_nonneg t) ht2R
  have hx_le1 : x ≤ 1 := by nlinarith only [hRxA, hR_nn, sq_nonneg A]
  have hmy_le1 : -y ≤ 1 := by nlinarith only [hRyE, hR_nn, sq_nonneg E]
  have hB_le2 : B ≤ 2 := by linarith only [hxy, hx_le1, hmy_le1]
  have hB_lo : (7 : ℝ) / 4 < B := by
    have : 7 / 4 * (1 - d ^ 2) < d := by nlinarith only [hd_lo, hd1]
    nlinarith only [hB_def, this, h1d2_pos]
  have hx_pos : 0 < x := by linarith only [hxy, hmy_le1, hB_lo]
  have hmy_pos : 0 < -y := by linarith only [hxy, hx_le1, hB_lo]
  -- Weighted AM-GM (λ = 2) on Bound (II):
  -- x * |A + w| ≤ 5/4 * (1 - x^2) - R - A^2,  (-y) * |E + w| ≤ 5/4 * (1 - y^2) - R - E^2
  have hAw : x * |A + w| ≤ 5 / 4 * (1 - x ^ 2) - R - A ^ 2 := by
    have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith only [hRxA, hR_nn, sq_nonneg A]
    have hrem : 0 ≤ 1 - R - x ^ 2 - A ^ 2 := by linarith only [hRxA]
    have hamgm : (1 - x ^ 2) * (1 - R - x ^ 2 - A ^ 2) ≤
        ((1 - x ^ 2) / 4 + (1 - R - x ^ 2 - A ^ 2)) ^ 2 := by
      nlinarith only [sq_nonneg ((1 - x ^ 2) / 4 - (1 - R - x ^ 2 - A ^ 2))]
    have hsq : (x * |A + w|) ^ 2 ≤ (5 / 4 * (1 - x ^ 2) - R - A ^ 2) ^ 2 := by
      have heq1 : (x * |A + w|) ^ 2 = x ^ 2 * (A + w) ^ 2 := by rw [mul_pow, sq_abs]
      have heq2 : (1 - x ^ 2) / 4 + (1 - R - x ^ 2 - A ^ 2) = 5 / 4 * (1 - x ^ 2) - R - A ^ 2 := by
        ring
      rw [heq1, ← heq2]
      exact le_trans hIIx hamgm
    have hrhs_nn : 0 ≤ 5 / 4 * (1 - x ^ 2) - R - A ^ 2 := by linarith only [h1x, hrem]
    nlinarith only [hsq, hrhs_nn, mul_nonneg hx_pos.le (abs_nonneg (A + w))]
  have hEw : (-y) * |E + w| ≤ 5 / 4 * (1 - y ^ 2) - R - E ^ 2 := by
    have h1y : 0 ≤ 1 - y ^ 2 := by nlinarith only [hRyE, hR_nn, sq_nonneg E]
    have hrem : 0 ≤ 1 - R - y ^ 2 - E ^ 2 := by linarith only [hRyE]
    have hamgm : (1 - y ^ 2) * (1 - R - y ^ 2 - E ^ 2) ≤
        ((1 - y ^ 2) / 4 + (1 - R - y ^ 2 - E ^ 2)) ^ 2 := by
      nlinarith only [sq_nonneg ((1 - y ^ 2) / 4 - (1 - R - y ^ 2 - E ^ 2))]
    have hsq : ((-y) * |E + w|) ^ 2 ≤ (5 / 4 * (1 - y ^ 2) - R - E ^ 2) ^ 2 := by
      have heq1 : ((-y) * |E + w|) ^ 2 = y ^ 2 * (E + w) ^ 2 := by rw [mul_pow, neg_sq, sq_abs]
      have heq2 : (1 - y ^ 2) / 4 + (1 - R - y ^ 2 - E ^ 2) = 5 / 4 * (1 - y ^ 2) - R - E ^ 2 := by
        ring
      rw [heq1, ← heq2]
      exact le_trans hIIy hamgm
    have hrhs_nn : 0 ≤ 5 / 4 * (1 - y ^ 2) - R - E ^ 2 := by linarith only [h1y, hrem]
    nlinarith only [hsq, hrhs_nn, mul_nonneg hmy_pos.le (abs_nonneg (E + w))]
  -- Combine into D + D^2/2 ≤ (5/4*(1-x^2)-R)/x + (5/4*(1-y^2)-R)/(-y)
  set D : ℝ := |A - E|
  have hD_up : D + D ^ 2 / 2 ≤
      (5 / 4 * (1 - x ^ 2) - R) / x + (5 / 4 * (1 - (-y) ^ 2) - R) / (-y) := by
    have h1 : |A + w| + A ^ 2 ≤ (5 / 4 * (1 - x ^ 2) - R) / x := by
      rw [le_div_iff₀ hx_pos]
      have : x * A ^ 2 ≤ A ^ 2 := by nlinarith only [hx_le1, sq_nonneg A]
      nlinarith only [hAw, this]
    have h2 : |E + w| + E ^ 2 ≤ (5 / 4 * (1 - (-y) ^ 2) - R) / (-y) := by
      rw [le_div_iff₀ hmy_pos, neg_sq]
      have : (-y) * E ^ 2 ≤ E ^ 2 := by nlinarith only [hmy_le1, sq_nonneg E]
      nlinarith only [hEw, this]
    have htri : D ≤ |A + w| + |E + w| := by
      have : A - E = (A + w) - (E + w) := by ring
      simpa only [D, this] using abs_sub (A + w) (E + w)
    have hcs : D ^ 2 / 2 ≤ A ^ 2 + E ^ 2 := by
      have : D ^ 2 = (A - E) ^ 2 := sq_abs (A - E)
      nlinarith only [this, sq_nonneg (A + E)]
    linarith only [h1, h2, htri, hcs]
  -- Lower bound on D using |cl| ≥ 1 and linearization T ≤ 5/4 * T^2 + 1/5
  set T : ℝ := |t|
  have hcl_ge1 : (1 : ℝ) ≤ |(cl : ℝ)| := by
    have : (1 : ℤ) ≤ |cl| := Int.one_le_abs hcl
    exact_mod_cast this
  have hD_lo : (d - d * R - (1 + d ^ 2) * (5 / 4 * t ^ 2 + 1 / 5) + d * t ^ 2) / (1 - d ^ 2) ≤ D := by
    have hnum_lo : d - (1 + d ^ 2) * T - d * |q| ≤ |(cl : ℝ) * d + (1 + d ^ 2) * t + d * q| := by
      have h1 : |(cl : ℝ) * d| - |(1 + d ^ 2) * t + d * q| ≤
          |(cl : ℝ) * d + ((1 + d ^ 2) * t + d * q)| := by
        have hadd := abs_add_le ((cl : ℝ) * d + ((1 + d ^ 2) * t + d * q))
          (-((1 + d ^ 2) * t + d * q))
        have hsimp : (cl : ℝ) * d + ((1 + d ^ 2) * t + d * q) + -((1 + d ^ 2) * t + d * q) =
            (cl : ℝ) * d := by ring
        rw [hsimp, abs_neg] at hadd
        linarith only [hadd]
      have h2 : |(cl : ℝ) * d| = |(cl : ℝ)| * d := by rw [abs_mul, abs_of_pos hd0]
      have h3 : |(1 + d ^ 2) * t + d * q| ≤ (1 + d ^ 2) * T + d * |q| := by
        calc |(1 + d ^ 2) * t + d * q|
            ≤ |(1 + d ^ 2) * t| + |d * q| := abs_add_le _ _
          _ = (1 + d ^ 2) * T + d * |q| := by
              rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 + d ^ 2), abs_of_pos hd0]
      have h4 : d ≤ |(cl : ℝ)| * d := by nlinarith only [hcl_ge1, hd0]
      have h5 : (cl : ℝ) * d + ((1 + d ^ 2) * t + d * q) = (cl : ℝ) * d + (1 + d ^ 2) * t + d * q := by
        ring
      rw [h5] at h1
      linarith only [h1, h2, h3, h4]
    have hT_lin : T ≤ 5 / 4 * t ^ 2 + 1 / 5 := by
      have : T ^ 2 = t ^ 2 := sq_abs t
      nlinarith only [this, sq_nonneg (T - 2 / 5)]
    have hnum_lo2 : d - d * R - (1 + d ^ 2) * (5 / 4 * t ^ 2 + 1 / 5) + d * t ^ 2 ≤
        |(cl : ℝ) * d + (1 + d ^ 2) * t + d * q| := by
      have hq_mul : d * |q| ≤ d * (R - t ^ 2) := mul_le_mul_of_nonneg_left hq hd0.le
      have hT_mul : (1 + d ^ 2) * T ≤ (1 + d ^ 2) * (5 / 4 * t ^ 2 + 1 / 5) :=
        mul_le_mul_of_nonneg_left hT_lin (by positivity)
      linarith only [hnum_lo, hq_mul, hT_mul]
    rw [show D = |(cl : ℝ) * d + (1 + d ^ 2) * t + d * q| / (1 - d ^ 2) by
      simp only [D, hAE, abs_div, abs_of_pos h1d2_pos]]
    exact div_le_div_of_nonneg_right hnum_lo2 h1d2_pos.le
  -- Linearization 2: 5/4 * D - 1/32 ≤ D + D^2 / 2
  have hD_lin : (5 : ℝ) / 4 * ((d - d * R - (1 + d ^ 2) * (5 / 4 * t ^ 2 + 1 / 5) + d * t ^ 2) /
      (1 - d ^ 2)) - 1 / 32 ≤
      (5 / 4 * (1 - x ^ 2) - R) / x + (5 / 4 * (1 - (-y) ^ 2) - R) / (-y) := by
    have h1 : 5 / 4 * D - 1 / 32 ≤ D + D ^ 2 / 2 := by nlinarith only [sq_nonneg (D - 1 / 4)]
    linarith only [h1, hD_lo, hD_up]
  -- WLOG p ≥ m by choosing (p, m) = max/min of (x, -y)
  by_cases hxy_cmp : -y ≤ x
  · have hp_sq : (3 : ℝ) / 4 ≤ x ^ 2 := by
      have hx_half : (7 : ℝ) / 8 < x := by linarith only [hxy, hxy_cmp, hB_lo]
      nlinarith only [hx_half]
    have ht2_811 : t ^ 2 ≤ (8 : ℝ) / 11 * (1 - x ^ 2) := by
      nlinarith only [hIIIx, hp_sq, sq_nonneg t]
    exact case_B_poly_contra hd_lo hd1 hB_def hB_le2 (by linarith only [hxy]) hxy_cmp hx_le1
      ht2R (by nlinarith only [hRxA, sq_nonneg A]) ht2_811 hD_lin
  · push Not at hxy_cmp
    have hp_sq : (3 : ℝ) / 4 ≤ (-y) ^ 2 := by
      have hy_half : (7 : ℝ) / 8 < -y := by linarith only [hxy, hxy_cmp, hB_lo]
      nlinarith only [hy_half]
    have ht2_811 : t ^ 2 ≤ (8 : ℝ) / 11 * (1 - (-y) ^ 2) := by
      have hIIIy' : t ^ 2 * (-y) ^ 2 ≤ 2 * (1 - t ^ 2 - (-y) ^ 2) := by simpa [neg_sq] using hIIIy
      nlinarith only [hIIIy', hp_sq, sq_nonneg t]
    have hD_lin' : (5 : ℝ) / 4 * ((d - d * R - (1 + d ^ 2) * (5 / 4 * t ^ 2 + 1 / 5) + d * t ^ 2) /
        (1 - d ^ 2)) - 1 / 32 ≤
        (5 / 4 * (1 - (-y) ^ 2) - R) / (-y) + (5 / 4 * (1 - x ^ 2) - R) / x := by
      linarith only [hD_lin]
    exact case_B_poly_contra hd_lo hd1 hB_def hB_le2 (by linarith only [hxy]) hxy_cmp.le hmy_le1
      ht2R (by nlinarith only [hRyE, sq_nonneg E]) ht2_811 hD_lin'

/- ### Section 6: Combining Everything into Smyth's Theorem -/

private lemma coeff_inv_leading_term {C_ps : PowerSeries ℤ} (hcc : PowerSeries.constantCoeff C_ps = 1)
    {k : ℕ} (hk : 1 ≤ k) (hzero : ∀ j, 1 ≤ j → j < k → PowerSeries.coeff j C_ps = 0) :
    let invC := PowerSeries.invOfUnit C_ps (1 : ℤˣ)
    PowerSeries.constantCoeff invC = 1 ∧
    (∀ j, 1 ≤ j → j < k → PowerSeries.coeff j invC = 0) ∧
    PowerSeries.coeff k invC = -PowerSeries.coeff k C_ps := by
  intro invC
  have hmul : C_ps * invC = 1 := PowerSeries.mul_invOfUnit C_ps (1 : ℤˣ) (by simpa using hcc)
  have hinv_cc : PowerSeries.constantCoeff invC = 1 := by
    simp [invC]
  have hinv_zero : ∀ j, 1 ≤ j → j < k → PowerSeries.coeff j invC = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj1 hjk
      have hcj := congr_arg (PowerSeries.coeff j) hmul
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, if_neg (by omega : j ≠ 0),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
          PowerSeries.coeff a C_ps * PowerSeries.coeff b invC)] at hcj
      have hterm0 : ∑ i ∈ Finset.range (j + 1),
          PowerSeries.coeff i C_ps * PowerSeries.coeff (j - i) invC =
          PowerSeries.coeff j invC := by
        rw [Finset.sum_eq_single 0]
        · simp [PowerSeries.coeff_zero_eq_constantCoeff, hcc]
        · intro i hi hi0
          have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [hzero i (by omega) (by omega), zero_mul]
        · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
      rw [hterm0] at hcj
      exact hcj
  have hinv_k : PowerSeries.coeff k invC = -PowerSeries.coeff k C_ps := by
    have hck := congr_arg (PowerSeries.coeff k) hmul
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, if_neg (by omega : k ≠ 0),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
        PowerSeries.coeff a C_ps * PowerSeries.coeff b invC),
      Finset.sum_range_succ] at hck
    have hhead : ∑ i ∈ Finset.range k,
        PowerSeries.coeff i C_ps * PowerSeries.coeff (k - i) invC =
        PowerSeries.coeff k invC := by
      rw [Finset.sum_eq_single 0]
      · simp [PowerSeries.coeff_zero_eq_constantCoeff, hcc]
      · intro i hi hi0
        have hi_lt : i < k := Finset.mem_range.mp hi
        rw [hzero i (by omega) hi_lt, zero_mul]
      · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
    rw [hhead, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, hinv_cc, mul_one] at hck
    omega
  exact ⟨hinv_cc, hinv_zero, hinv_k⟩

private lemma smyth_core_pos {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    {a b α β : ℕ → ℝ} {C_ps : PowerSeries ℤ}
    (ha_orth : ∀ m : ℕ, HasSum (fun n => a n * a (n + m)) (if m = 0 then 1 else 0))
    (hb_orth : ∀ m : ℕ, HasSum (fun n => b n * b (n + m)) (if m = 0 then 1 else 0))
    (hα_orth : ∀ m : ℕ, HasSum (fun n => α n * α (n + m)) (if m = 0 then 1 else 0))
    (hβ_orth : ∀ m : ℕ, HasSum (fun n => β n * β (n + m)) (if m = 0 then 1 else 0))
    (ha0 : a 0 = d) (hb0 : b 0 = d) (hα0 : α 0 = 0) (hβ0 : β 0 = 0)
    (hC_cc : PowerSeries.constantCoeff C_ps = 1)
    {k : ℕ} (hk : 1 ≤ k)
    (hC_zero : ∀ j, 1 ≤ j → j < k → PowerSeries.coeff j C_ps = 0)
    (hC_pos : 1 ≤ PowerSeries.coeff k C_ps)
    (hG_eq_CH : PowerSeries.mk a = PowerSeries.map (algebraMap ℤ ℝ) C_ps * PowerSeries.mk b)
    (hG1_H1_eq : PowerSeries.C (1 - d ^ 2) * (PowerSeries.mk α - PowerSeries.mk β) =
      (PowerSeries.map (algebraMap ℤ ℝ) C_ps - 1) *
        (PowerSeries.C d + PowerSeries.mk β) *
        (1 + PowerSeries.C d * PowerSeries.mk α)) :
    d ^ 3 + d ^ 2 ≤ 1 := by
  set c : ℕ → ℤ := fun n => PowerSeries.coeff n C_ps
  have hc0 : c 0 = 1 := by simpa [c, PowerSeries.coeff_zero_eq_constantCoeff] using hC_cc
  have hc_zero : ∀ j, 1 ≤ j → j < k → c j = 0 := hC_zero
  have hc_pos : 1 ≤ c k := hC_pos
  have hCR_coeff : ∀ n, PowerSeries.coeff n (PowerSeries.map (algebraMap ℤ ℝ) C_ps) = (c n : ℝ) := by
    intro n; simp [c, PowerSeries.coeff_map]
  have hak_sub_bk : a k - b k = (c k : ℝ) * d := by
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
      · rw [hCR_coeff 0, hc0]; simp
      · intro i hi hi0
        have hi_lt : i < k := Finset.mem_range.mp hi
        rw [hCR_coeff, hc_zero i (by omega) hi_lt, Int.cast_zero, zero_mul]
      · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
    rw [hhead, Nat.sub_self, PowerSeries.coeff_mk, hCR_coeff, hb0] at hck
    linarith only [hck]
  by_cases hck2 : 2 ≤ c k
  · have hak : |a k| ≤ 1 - d ^ 2 := by simpa [ha0] using abs_coeff_le_one_sub_sq ha_orth hk
    have hbk : |b k| ≤ 1 - d ^ 2 := by simpa [hb0] using abs_coeff_le_one_sub_sq hb_orth hk
    have hckR : (2 : ℝ) ≤ (c k : ℝ) := by exact_mod_cast hck2
    have h1 : 2 * d ≤ a k - b k := by nlinarith only [hak_sub_bk, hckR, hd0]
    have h2 : a k - b k ≤ 2 * (1 - d ^ 2) := by linarith only [(abs_le.mp hak).2, (abs_le.mp hbk).1]
    nlinarith only [h1, h2, hd0, hd1]
  · have hck1 : c k = 1 := by omega
    by_cases hB : ∃ l, k < l ∧ l < 2 * k ∧ c l ≠ 0
    · by_contra hd_gt
      push Not at hd_gt
      classical
      set l := Nat.find hB
      have hl_spec : k < l ∧ l < 2 * k ∧ c l ≠ 0 := Nat.find_spec hB
      have hl_min : ∀ j, k < j → j < l → c j = 0 := by
        intro j hkj hjl
        by_contra hne
        exact Nat.find_min hB hjl ⟨hkj, by omega, hne⟩
      set r := l - k
      have hr1 : 1 ≤ r := by omega
      have hrk : r < k := by omega
      have hkr_eq : k + r = l := by omega
      set P : PowerSeries ℝ := (PowerSeries.C d + PowerSeries.mk β) * (1 + PowerSeries.C d * PowerSeries.mk α)
      have hCm1_coeff : ∀ j, PowerSeries.coeff j (PowerSeries.map (algebraMap ℤ ℝ) C_ps - 1) =
          if j = 0 then 0 else (c j : ℝ) := by
        intro j
        rw [map_sub, hCR_coeff, PowerSeries.coeff_one]
        split_ifs with hj
        · subst hj; simp [hc0]
        · simp
      have hcoeff_G1 : ∀ n, (1 - d ^ 2) * (α n - β n) =
          ∑ i ∈ Finset.range (n + 1),
            (if i = 0 then 0 else (c i : ℝ)) * PowerSeries.coeff (n - i) P := by
        intro n
        have hcn := congr_arg (PowerSeries.coeff n) hG1_H1_eq
        rw [PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
          mul_assoc, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
            PowerSeries.coeff i (PowerSeries.map (algebraMap ℤ ℝ) C_ps - 1) *
              PowerSeries.coeff j P)] at hcn
        simpa only [hCm1_coeff] using hcn
      have h1d2_ne : 1 - d ^ 2 ≠ 0 := by nlinarith only [hd0, hd1]
      have hα_eq_β : ∀ j, j < k → α j = β j := by
        intro j hjk
        have h := hcoeff_G1 j
        have hsum0 : ∑ i ∈ Finset.range (j + 1),
            (if i = 0 then 0 else (c i : ℝ)) * PowerSeries.coeff (j - i) P = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hi_lt : i < k := by have := Finset.mem_range.mp hi; omega
          split_ifs with hi0
          · ring
          · rw [hc_zero i (by omega) hi_lt, Int.cast_zero, zero_mul]
        rw [hsum0] at h
        have hsub0 : α j - β j = 0 := (mul_eq_zero.mp h).resolve_left h1d2_ne
        linarith only [hsub0]
      have hP0 : PowerSeries.coeff 0 P = d := by
        simp only [P, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_add, map_one,
          PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_mk, hα0, hβ0, add_zero, mul_zero,
          mul_one]
      have hαk_sub_βk : α k - β k = d / (1 - d ^ 2) := by
        have h := hcoeff_G1 k
        have hsum : ∑ i ∈ Finset.range (k + 1),
            (if i = 0 then 0 else (c i : ℝ)) * PowerSeries.coeff (k - i) P = d := by
          rw [Finset.sum_eq_single k]
          · simp [show k ≠ 0 by omega, hck1, hP0]
          · intro i hi hik
            have hi_lt : i < k := by have := Finset.mem_range.mp hi; omega
            split_ifs with hi0
            · ring
            · rw [hc_zero i (by omega) hi_lt, Int.cast_zero, zero_mul]
          · intro habs; exact absurd (Finset.mem_range.mpr (by omega)) habs
        rw [hsum] at h
        rw [eq_div_iff h1d2_ne, mul_comm]
        exact h
      set q : ℝ := ∑ j ∈ Finset.Icc 1 (r - 1), α j * α (r - j)
      have hPr : PowerSeries.coeff r P = (1 + d ^ 2) * α r + d * q := by
        simp only [P]
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
          PowerSeries.coeff i (PowerSeries.C d + PowerSeries.mk β) *
            PowerSeries.coeff j (1 + PowerSeries.C d * PowerSeries.mk α))]
        have hterm : ∀ i ∈ Finset.range (r + 1),
            PowerSeries.coeff i (PowerSeries.C d + PowerSeries.mk β) *
              PowerSeries.coeff (r - i) (1 + PowerSeries.C d * PowerSeries.mk α) =
            if i = 0 then d ^ 2 * α r
            else if i = r then α r
            else d * (α i * α (r - i)) := by
          intro i hi
          have hi_le : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          simp only [map_add, PowerSeries.coeff_C, PowerSeries.coeff_mk, PowerSeries.coeff_one,
            PowerSeries.coeff_C_mul]
          by_cases hi0 : i = 0
          · subst hi0
            have hr0 : r ≠ 0 := by omega
            simp only [↓reduceIte, Nat.sub_zero, hr0, hβ0, add_zero, zero_add]
            ring
          · by_cases hir : i = r
            · subst hir
              simp only [hi0, ↓reduceIte, Nat.sub_self, zero_add, hα0, mul_zero, add_zero, mul_one]
              exact (hα_eq_β r hrk).symm
            · have hri : r - i ≠ 0 := by omega
              simp only [hi0, hir, hri, ↓reduceIte, zero_add]
              rw [hα_eq_β i (by omega)]
              ring
        rw [Finset.sum_congr rfl hterm]
        rw [Finset.sum_range_succ]
        have hmid : ∑ i ∈ Finset.range (r - 1),
            (if i + 1 = 0 then d ^ 2 * α r
              else if i + 1 = r then α r
              else d * (α (i + 1) * α (r - (i + 1)))) = d * q := by
          rw [show q = ∑ i ∈ Finset.range (r - 1), α (i + 1) * α (r - (i + 1)) by
            simp only [q]
            refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
            · intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega
            · intro j₁ hj₁ j₂ hj₂ heq
              simp only [Finset.mem_Icc] at hj₁ hj₂; omega
            · intro i hi
              simp only [Finset.mem_range] at hi
              exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro j hj
              simp only [Finset.mem_Icc] at hj
              have h1 : j - 1 + 1 = j := by omega
              rw [h1]]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hilt : i < r - 1 := Finset.mem_range.mp hi
          have h2 : i + 1 ≠ r := by omega
          simp [h2]
        have hr0 : r ≠ 0 := by omega
        have hlen : r - 1 + 1 = r := by omega
        set F : ℕ → ℝ := fun j =>
          if j = 0 then d ^ 2 * α r else if j = r then α r else d * (α j * α (r - j))
        have hsplit_r : ∑ j ∈ Finset.range r, F j =
            ∑ i ∈ Finset.range (r - 1), F (i + 1) + d ^ 2 * α r := by
          conv_lhs => rw [← hlen]
          rw [Finset.sum_range_succ']
          simp [F]
        change ∑ j ∈ Finset.range r, F j + F r = _
        rw [hsplit_r]
        have hmid' : ∑ i ∈ Finset.range (r - 1), F (i + 1) = d * q := hmid
        rw [hmid']
        simp only [F, hr0, ↓reduceIte]
        ring
      have hαkr_sub_βkr : α (k + r) - β (k + r) =
          ((c l : ℝ) * d + (1 + d ^ 2) * α r + d * q) / (1 - d ^ 2) := by
        have h := hcoeff_G1 (k + r)
        have hsum : ∑ i ∈ Finset.range (k + r + 1),
            (if i = 0 then 0 else (c i : ℝ)) * PowerSeries.coeff (k + r - i) P =
            (c l : ℝ) * d + (1 + d ^ 2) * α r + d * q := by
          have hpair : ({k, l} : Finset ℕ) ⊆ Finset.range (k + r + 1) := by
            intro i hi
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            simp only [Finset.mem_range]; omega
          rw [← Finset.sum_subset hpair]
          · rw [Finset.sum_pair (by omega : k ≠ l)]
            have hk0 : k ≠ 0 := by omega
            have hl0 : l ≠ 0 := by omega
            have hsubk : k + r - k = r := by omega
            have hsubl : k + r - l = 0 := by omega
            simp only [hk0, hl0, ↓reduceIte, hck1, Int.cast_one, one_mul, hsubk, hsubl, hPr, hP0]
            ring
          · intro i hi hnot
            simp only [Finset.mem_range] at hi
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            split_ifs with hi0
            · ring
            · by_cases hik : i < k
              · rw [hc_zero i (by omega) hik, Int.cast_zero, zero_mul]
              · have hki : k < i := by omega
                have hil : i < l := by omega
                rw [hl_min i hki hil, Int.cast_zero, zero_mul]
        rw [hsum] at h
        rw [eq_div_iff h1d2_ne, mul_comm]
        exact h
      set R : ℝ := ∑ j ∈ Finset.Icc 1 r, α j ^ 2
      have ht2R : α r ^ 2 ≤ R := by
        exact Finset.single_le_sum (fun j _ => sq_nonneg (α j))
          (Finset.mem_Icc.mpr ⟨hr1, le_rfl⟩)
      have hq_bound : |q| ≤ R - α r ^ 2 := by
        have hR_split : R - α r ^ 2 = ∑ j ∈ Finset.Icc 1 (r - 1), α j ^ 2 := by
          have hIcc : Finset.Icc 1 r = insert r (Finset.Icc 1 (r - 1)) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : r ∉ Finset.Icc 1 (r - 1) := by simp only [Finset.mem_Icc]; omega
          simp only [R, hIcc, Finset.sum_insert hnot]
          ring
        rw [hR_split]
        calc |q| ≤ ∑ j ∈ Finset.Icc 1 (r - 1), |α j * α (r - j)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ Finset.Icc 1 (r - 1), (α j ^ 2 + α (r - j) ^ 2) / 2 := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul]
              nlinarith only [sq_nonneg (|α j| - |α (r - j)|), sq_abs (α j), sq_abs (α (r - j))]
          _ = (∑ j ∈ Finset.Icc 1 (r - 1), α j ^ 2 +
                ∑ j ∈ Finset.Icc 1 (r - 1), α (r - j) ^ 2) / 2 := by
              rw [← Finset.sum_div, Finset.sum_add_distrib]
          _ = ∑ j ∈ Finset.Icc 1 (r - 1), α j ^ 2 := by
              have hrev : ∑ j ∈ Finset.Icc 1 (r - 1), α (r - j) ^ 2 =
                  ∑ j ∈ Finset.Icc 1 (r - 1), α j ^ 2 := by
                refine Finset.sum_bij (fun j _ => r - j) ?_ ?_ ?_ ?_
                · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
                · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
                · intro j hj
                  simp only [Finset.mem_Icc] at hj
                  exact ⟨r - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                · intro _ _; rfl
              rw [hrev]; ring
      have hRxA : R + α k ^ 2 + α (k + r) ^ 2 ≤ 1 := by
        have hdisj1 : k ∉ Finset.Icc 1 r := by simp only [Finset.mem_Icc]; omega
        have hdisj2 : k + r ∉ insert k (Finset.Icc 1 r) := by
          simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        have h := finset_sum_sq_le_one hα_orth (insert (k + r) (insert k (Finset.Icc 1 r)))
        rw [Finset.sum_insert hdisj2, Finset.sum_insert hdisj1] at h
        linarith only [h]
      have hR_eq_β : R = ∑ j ∈ Finset.Icc 1 r, β j ^ 2 := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j < k := by have := (Finset.mem_Icc.mp hj).2; omega
        rw [hα_eq_β j hjk]
      have hRyE : R + β k ^ 2 + β (k + r) ^ 2 ≤ 1 := by
        rw [hR_eq_β]
        have hdisj1 : k ∉ Finset.Icc 1 r := by simp only [Finset.mem_Icc]; omega
        have hdisj2 : k + r ∉ insert k (Finset.Icc 1 r) := by
          simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        have h := finset_sum_sq_le_one hβ_orth (insert (k + r) (insert k (Finset.Icc 1 r)))
        rw [Finset.sum_insert hdisj2, Finset.sum_insert hdisj1] at h
        linarith only [h]
      have hIIx := orthog_bound_II hα_orth hα0 hr1 hrk
      have hIIy := orthog_bound_II hβ_orth hβ0 hr1 hrk
      rw [← hR_eq_β, ← hα_eq_β (k - r) (by omega)] at hIIy
      have hIIIx := orthog_bound_III hα_orth hα0 hr1 hrk
      have hIIIy := orthog_bound_III hβ_orth hβ0 hr1 hrk
      rw [← hα_eq_β r hrk] at hIIIy
      exact case_B_algebra hd0 hd1 hd_gt hl_spec.2.2 hαk_sub_βk hαkr_sub_βkr
        ht2R hq_bound hRxA hRyE hIIx hIIy hIIIx hIIIy
    · push Not at hB
      have ha2k_sub_b2k : a (2 * k) - b (2 * k) = b k + (c (2 * k) : ℝ) * d := by
        have hc2k := congr_arg (PowerSeries.coeff (2 * k)) hG_eq_CH
        rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
            PowerSeries.coeff i (PowerSeries.map (algebraMap ℤ ℝ) C_ps) *
              PowerSeries.coeff j (PowerSeries.mk b))] at hc2k
        have hsub3 : ({0, k, 2 * k} : Finset ℕ) ⊆ Finset.range (2 * k + 1) := by
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          simp only [Finset.mem_range]; omega
        rw [← Finset.sum_subset hsub3] at hc2k
        · have h0k : (0 : ℕ) ≠ k := by omega
          have h02k : (0 : ℕ) ≠ 2 * k := by omega
          have hk2k : k ≠ 2 * k := by omega
          rw [Finset.sum_insert (by simp [h0k, h02k]), Finset.sum_insert (by simp [hk2k]),
            Finset.sum_singleton] at hc2k
          have h2kk : 2 * k - k = k := by omega
          simp only [hCR_coeff, PowerSeries.coeff_mk, hc0, hck1, Int.cast_one, one_mul,
            Nat.sub_zero, h2kk, Nat.sub_self, hb0] at hc2k
          linarith only [hc2k]
        · intro i hi hnot
          simp only [Finset.mem_range] at hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          rw [hCR_coeff]
          by_cases hik : i < k
          · rw [hc_zero i (by omega) hik, Int.cast_zero, zero_mul]
          · rw [hB i (by omega) (by omega), Int.cast_zero, zero_mul]
      have hak_sub_bk' : a k - b k = d := by simpa [hck1] using hak_sub_bk
      have hak : |a k| ≤ 1 - d ^ 2 := by simpa [ha0] using abs_coeff_le_one_sub_sq ha_orth hk
      have hbk : |b k| ≤ 1 - d ^ 2 := by simpa [hb0] using abs_coeff_le_one_sub_sq hb_orth hk
      have ha_hi := schur_upper_2k ha_orth hk (by linarith only [ha0, hd0]) (by linarith only [ha0, hd1])
      have ha_lo := schur_lower_2k ha_orth hk (by linarith only [ha0, hd0])
      have hb_hi := schur_upper_2k hb_orth hk (by linarith only [hb0, hd0]) (by linarith only [hb0, hd1])
      have hb_lo := schur_lower_2k hb_orth hk (by linarith only [hb0, hd0])
      rw [ha0] at ha_hi ha_lo
      rw [hb0] at hb_hi hb_lo
      exact case_A_algebra hd0 hd1 hak_sub_bk' ha2k_sub_b2k hak hbk ha_hi ha_lo hb_hi hb_lo

private lemma smyth_reduced {f : ℤ[X]} (hi : Irreducible f) (hmon : f.Monic)
    (hc0 : f.coeff 0 = 1 ∨ f.coeff 0 = -1)
    (hM : 1 < LehmerMahlerMeasureProblem.mahlerMeasureZ f)
    (hf' : f.reverse ≠ f) (hf'' : f.reverse ≠ -f) :
    (1 / LehmerMahlerMeasureProblem.mahlerMeasureZ f) ^ 3 +
      (1 / LehmerMahlerMeasureProblem.mahlerMeasureZ f) ^ 2 ≤ 1 := by
  set d : ℝ := 1 / LehmerMahlerMeasureProblem.mahlerMeasureZ f
  have hd0 : 0 < d := by positivity
  have hd1 : d < 1 := (div_lt_one (by linarith : 0 < LehmerMahlerMeasureProblem.mahlerMeasureZ f)).mpr hM
  obtain ⟨a, b, α, β, C_ps, ha_orth, hb_orth, hα_orth, hβ_orth,
    ha0, hb0, hα0, hβ0, hC_cc, hC_ne1, hG_eq_CH, hG1_H1_eq⟩ :=
    extract_smyth_sequences hi hmon hc0 hM hf' hf''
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
    intro j hj1 hjk
    by_contra hne
    exact Nat.find_min hex hjk ⟨hj1, hne⟩
  by_cases hpos : 1 ≤ PowerSeries.coeff k C_ps
  · exact smyth_core_pos hd0 hd1 ha_orth hb_orth hα_orth hβ_orth ha0 hb0 hα0 hβ0
      hC_cc hk_spec.1 hC_zero hpos hG_eq_CH hG1_H1_eq
  · -- Swap (a, b, α, β, C_ps) with (b, a, β, α, invOfUnit C_ps 1)
    have hneg : PowerSeries.coeff k C_ps ≤ -1 := by omega
    set invC := PowerSeries.invOfUnit C_ps (1 : ℤˣ)
    obtain ⟨hinv_cc, hinv_zero, hinv_k⟩ := coeff_inv_leading_term hC_cc hk_spec.1 hC_zero
    have hinv_k' : PowerSeries.coeff k invC = -PowerSeries.coeff k C_ps := hinv_k
    have hinv_pos : 1 ≤ PowerSeries.coeff k invC := by omega
    have hC_mul_inv : PowerSeries.map (algebraMap ℤ ℝ) C_ps *
        PowerSeries.map (algebraMap ℤ ℝ) invC = 1 := by
      rw [← map_mul, PowerSeries.mul_invOfUnit C_ps (1 : ℤˣ) (by simpa using hC_cc), map_one]
    have hH_eq_invG : PowerSeries.mk b =
        PowerSeries.map (algebraMap ℤ ℝ) invC * PowerSeries.mk a := by
      calc PowerSeries.mk b = 1 * PowerSeries.mk b := (one_mul _).symm
        _ = (PowerSeries.map (algebraMap ℤ ℝ) invC * PowerSeries.map (algebraMap ℤ ℝ) C_ps) *
            PowerSeries.mk b := by
            rw [mul_comm (PowerSeries.map (algebraMap ℤ ℝ) invC), hC_mul_inv]
        _ = PowerSeries.map (algebraMap ℤ ℝ) invC * PowerSeries.mk a := by
            rw [mul_assoc, ← hG_eq_CH]
    have hH1_G1_eq : PowerSeries.C (1 - d ^ 2) * (PowerSeries.mk β - PowerSeries.mk α) =
        (PowerSeries.map (algebraMap ℤ ℝ) invC - 1) *
          (PowerSeries.C d + PowerSeries.mk α) *
          (1 + PowerSeries.C d * PowerSeries.mk β) := by
      have hprod_rel : (PowerSeries.C d + PowerSeries.mk α) * (1 + PowerSeries.C d * PowerSeries.mk β) =
          PowerSeries.map (algebraMap ℤ ℝ) C_ps *
            ((PowerSeries.C d + PowerSeries.mk β) * (1 + PowerSeries.C d * PowerSeries.mk α)) := by
        have hC1d2 : PowerSeries.C (1 - d ^ 2) = 1 - PowerSeries.C d ^ 2 := by
          simp [map_sub, map_pow]
        rw [hC1d2] at hG1_H1_eq
        linear_combination hG1_H1_eq
      have hinv_prod : PowerSeries.map (algebraMap ℤ ℝ) invC *
          ((PowerSeries.C d + PowerSeries.mk α) * (1 + PowerSeries.C d * PowerSeries.mk β)) =
          (PowerSeries.C d + PowerSeries.mk β) * (1 + PowerSeries.C d * PowerSeries.mk α) := by
        rw [hprod_rel, ← mul_assoc, mul_comm (PowerSeries.map (algebraMap ℤ ℝ) invC),
          hC_mul_inv, one_mul]
      have hC1d2 : PowerSeries.C (1 - d ^ 2) = 1 - PowerSeries.C d ^ 2 := by
        simp [map_sub, map_pow]
      rw [hC1d2]
      linear_combination -hinv_prod
    exact smyth_core_pos hd0 hd1 hb_orth ha_orth hβ_orth hα_orth hb0 ha0 hβ0 hα0
      hinv_cc hk_spec.1 hinv_zero hinv_pos hH_eq_invG hH1_G1_eq

private lemma irreducible_neg_poly {f : ℤ[X]} (hi : Irreducible f) : Irreducible (-f) := by
  refine ⟨fun hu => hi.not_isUnit ?_, fun a b hab => ?_⟩
  · obtain ⟨u, hu⟩ := hu
    exact ⟨-u, by simp [hu]⟩
  · have h : f = (-a) * b := by rw [neg_mul, ← hab, neg_neg]
    rcases hi.isUnit_or_isUnit h with ⟨u, hu⟩ | hb
    · left; exact ⟨-u, by simp [hu]⟩
    · right; exact hb

end SmythProof

theorem SmythProof.not_reciprocal (f : ℤ[X]) (hi : Irreducible f)
    (hf : LehmerMahlerMeasureProblem.mahlerMeasureZ f > 1) (hf' : f.reverse ≠ f) :
    LehmerMahlerMeasureProblem.mahlerMeasureZ f ≥ LehmerMahlerMeasureProblem.mahlerMeasureZ (X^3 - X - 1) := by
  revert f hi hf hf'
  intro f hi hf hf'
  obtain ⟨θ, hθ1, hθ2, hθeq, hMθ⟩ := SmythProof.mahlerMeasureZ_plastic
  rw [hMθ]
  suffices hpos_lc : ∀ g : ℤ[X], Irreducible g →
      LehmerMahlerMeasureProblem.mahlerMeasureZ g > 1 → g.reverse ≠ g →
      0 < g.leadingCoeff → θ ≤ LehmerMahlerMeasureProblem.mahlerMeasureZ g by
    have hlc_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hi.ne_zero
    rcases lt_or_gt_of_ne hlc_ne with hneg | hpos
    · have h1 := hpos_lc (-f) (SmythProof.irreducible_neg_poly hi)
        (by rwa [SmythProof.mahlerMeasureZ_neg])
        (by rw [Polynomial.reverse_neg]; exact neg_inj.not.mpr hf')
        (by rw [Polynomial.leadingCoeff_neg]; omega)
      rwa [SmythProof.mahlerMeasureZ_neg] at h1
    · exact hpos_lc f hi hf hf' hpos
  intro g hgi hgf hgf' hglc
  obtain ⟨_, _, hgc0_ne, hgrev_neg⟩ := SmythProof.reduced_properties hgi hgf hgf'
  by_cases hlc2 : 2 ≤ g.leadingCoeff
  · have hge := SmythProof.mahlerMeasureZ_ge_abs_leadingCoeff g
    have h2 : (2 : ℝ) ≤ |(g.leadingCoeff : ℝ)| := by
      have : (2 : ℝ) ≤ (g.leadingCoeff : ℝ) := by exact_mod_cast hlc2
      rw [abs_of_nonneg (by linarith)]
      exact this
    linarith
  · have hmon : g.Monic := by
      rw [Polynomial.Monic]
      omega
    by_cases hc02 : 2 ≤ |g.coeff 0|
    · have hge := SmythProof.mahlerMeasureZ_ge_abs_coeff_zero g
      have h2 : (2 : ℝ) ≤ |(g.coeff 0 : ℝ)| := by exact_mod_cast hc02
      linarith
    · have hc0_pm : g.coeff 0 = 1 ∨ g.coeff 0 = -1 := by
        have h1 : |g.coeff 0| ≤ 1 := by omega
        have h2 : -1 ≤ g.coeff 0 ∧ g.coeff 0 ≤ 1 := abs_le.mp h1
        omega
      have hd := SmythProof.smyth_reduced hgi hmon hc0_pm hgf hgf' hgrev_neg
      exact SmythProof.ge_plastic_of_inv_cube_add_sq_le_one hgf hθ1 hθeq hd
