import OMAStatements.S_mo_115515

open OMA.S_mo_115515

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_115515.main) := by
  intro h
  obtain ⟨C, hC, hz⟩ := h 2 (by norm_num) (1 / 4) (by norm_num)
  set s : ℝ := C ^ 2 with hs_def
  have hs : 0 < s := by positivity
  have h1s : 0 < 1 + s ^ 2 := by positivity
  set w : ℂ := ⟨(1 - s ^ 2) / (1 + s ^ 2), 2 * s / (1 + s ^ 2)⟩ with hw_def
  have hw : ‖w‖ = 1 := by
    rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
    simp only [hw_def]
    field_simp
    ring
  set z : Fin 2 → ℂ := ![1, w]
  have hzn : ∀ j, ‖z j‖ = 1 := fun j => by fin_cases j <;> simp [z, hw]
  have key := hz z hzn
  -- the determinant
  set d : ℝ := 4 * s ^ 2 / (1 + s ^ 2) with hd_def
  have hdetV : (V 2 z).det = w - 1 := by
    rw [Matrix.det_fin_two]; simp [V, z]
  have hns : Complex.normSq (w - 1) = d := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hw_def]
    rw [hd_def]; field_simp; ring
  have hdet : (A 2 z).det = (d : ℂ) := by
    rw [A, Matrix.det_mul, Matrix.det_conjTranspose, hdetV, ← hns, Complex.normSq_eq_conj_mul_self]
    rfl
  have htr : (A 2 z).trace = 4 := by
    rw [Matrix.trace_fin_two]
    simp [A, Matrix.mul_apply, Fin.sum_univ_two, V, z, Complex.conj_mul', hw]
    norm_num
  have hA : (A 2 z).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self _
  have hsum : hA.eigenvalues 0 + hA.eigenvalues 1 = 4 := by
    have := hA.trace_eq_sum_eigenvalues
    rw [htr, Fin.sum_univ_two] at this
    have h2 := congrArg Complex.re this
    simp at h2
    linarith
  have hprod : hA.eigenvalues 0 * hA.eigenvalues 1 = d := by
    have := hA.det_eq_prod_eigenvalues
    rw [hdet, Fin.prod_univ_two] at this
    have h2 := congrArg Complex.re this
    simp at h2
    linarith
  have hspec := hA.spectrum_real_eq_range_eigenvalues
  have hbdd : BddBelow (Set.range hA.eigenvalues) := (Set.finite_range _).bddBelow
  have hl0 : lam1 2 z ≤ hA.eigenvalues 0 := by
    rw [lam1, hspec]; exact csInf_le hbdd ⟨0, rfl⟩
  have hl1 : lam1 2 z ≤ hA.eigenvalues 1 := by
    rw [lam1, hspec]; exact csInf_le hbdd ⟨1, rfl⟩
  have hd0 : 0 < d := by positivity
  have hlam : lam1 2 z ≤ d / 2 := by
    rcases le_or_gt (hA.eigenvalues 1) 0 with hb | hb
    · linarith
    rcases le_or_gt (hA.eigenvalues 0) 0 with ha | ha
    · linarith
    rcases le_total 2 (hA.eigenvalues 0) with ha2 | ha2 <;> nlinarith
  rw [hdet, Complex.ofReal_re, show (1 : ℝ) / ((2 : ℕ) : ℝ) + 1 / 4 = 3 / 4 by norm_num] at key
  have hdsmall : d < (2 * C) ^ 4 := by
    have : d ≤ 4 * s ^ 2 := by
      rw [hd_def, div_le_iff₀ h1s]; nlinarith [sq_nonneg s]
    have h4 : (2 * C) ^ 4 = 16 * s ^ 2 := by rw [hs_def]; ring
    nlinarith
  have hq : d ^ ((1 : ℝ) / 4) < 2 * C := by
    have := Real.rpow_lt_rpow hd0.le hdsmall (by norm_num : (0 : ℝ) < 1 / 4)
    have h2 : ((2 * C) ^ 4) ^ ((1 : ℝ) / 4) = 2 * C := by
      rw [show ((1 : ℝ) / 4) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    rwa [h2] at this
  have hsplit : d = d ^ ((1 : ℝ) / 4) * d ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_add hd0]; norm_num
  have hpos : 0 < d ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hd0 _
  have h5 := mul_lt_mul_of_pos_right hq hpos
  rw [← hsplit] at h5
  linarith
