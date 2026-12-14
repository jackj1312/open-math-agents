import OMAStatements.S_mo_369233

open OMA.S_mo_369233

theorem OMA.solution : type_of% @OMA.S_mo_369233.main := by
  intro p q hp hq a b hab φ ψ hcont hder hsys
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab.le
  have hFc : ContinuousOn (fun t => (φ t)^(p-1) * (ψ t)^(q-1)) (Set.Icc a b) := fun t ht =>
    (((hder t ht).1.continuousAt.pow _).mul ((hder t ht).2.1.continuousAt.pow _)).continuousWithinAt
  have hFi : IntervalIntegrable (fun t => (φ t)^(p-1) * (ψ t)^(q-1)) MeasureTheory.volume a b :=
    hFc.intervalIntegrable_of_Icc hab.le
  have hwc : Continuous (weight p q) := by
    unfold weight
    fun_prop
  have hpt : ∀ t ∈ Set.Icc a b,
      (weight p q ∘ deriv φ) t * deriv (deriv φ) t = (φ t)^(p-1) * (ψ t)^(q-1) := by
    intro t ht
    obtain ⟨h0, hpos, heq, hsq⟩ := hsys t ht
    have hs : Real.sqrt (1 - (deriv φ t)^2) = deriv ψ t := by
      rw [show 1 - (deriv φ t)^2 = (deriv ψ t)^2 by linarith]
      exact Real.sqrt_sq hpos.le
    simp only [Function.comp, weight, hs]
    rw [← heq]
    ring
  have key : (∫ t in a..b, (φ t)^(p-1) * (ψ t)^(q-1))
      = ∫ u in deriv φ a..deriv φ b, weight p q u := by
    rw [← intervalIntegral.integral_comp_mul_deriv (f := deriv φ) (f' := deriv (deriv φ))
      (g := weight p q)]
    · exact intervalIntegral.integral_congr fun t ht => (hpt t (huIcc ▸ ht)).symm
    · exact fun t ht => (hder t (huIcc ▸ ht)).2.2
    · rwa [huIcc]
    · exact hwc
  have hbound : ∀ u : ℝ, -1 ≤ u → u ≤ 1 → |weight p q u| ≤ 1 := by
    intro u hu1 hu2
    unfold weight
    rw [abs_mul, abs_pow, abs_pow]
    have h1 : |u| ≤ 1 := abs_le.mpr ⟨hu1, hu2⟩
    have h2 : |Real.sqrt (1 - u^2)| ≤ 1 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (Real.sqrt_le_sqrt (by nlinarith)).trans_eq Real.sqrt_one
    exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) h1) (pow_nonneg (abs_nonneg _) _)
      (pow_le_one₀ (abs_nonneg _) h2)
  have ha := (hsys a ⟨le_rfl, hab.le⟩).2.2.2
  have hb := (hsys b ⟨hab.le, le_rfl⟩).2.2.2
  have ha1 : -1 ≤ deriv φ a ∧ deriv φ a ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (deriv ψ a), sq_nonneg (deriv φ a + 1),
      sq_nonneg (deriv φ a - 1)]
  have hb1 : -1 ≤ deriv φ b ∧ deriv φ b ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (deriv ψ b), sq_nonneg (deriv φ b + 1),
      sq_nonneg (deriv φ b - 1)]
  have hab2 : |∫ u in deriv φ a..deriv φ b, weight p q u| ≤ 2 := by
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := deriv φ a)
      (b := deriv φ b) (C := 1) (f := weight p q) (by
        intro u hu
        rw [Real.norm_eq_abs]
        rcases Set.mem_uIoc.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact hbound u (by linarith) (by linarith))
    rw [Real.norm_eq_abs] at hn
    have hd : |deriv φ b - deriv φ a| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  refine ⟨key, by rwa [key], ?_⟩
  intro c hc hcF
  have hmono : (∫ t in a..b, c) ≤ ∫ t in a..b, (φ t)^(p-1) * (ψ t)^(q-1) :=
    intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hFi hcF
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hle : (∫ t in a..b, (φ t)^(p-1) * (ψ t)^(q-1)) ≤ 2 :=
    (le_abs_self _).trans (by rwa [key])
  rw [le_div_iff₀ hc]
  nlinarith
