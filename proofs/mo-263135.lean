import OMAStatements.S_mo_263135

open OMA.S_mo_263135
open Set MeasureTheory Function
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_263135.main := by
  refine ⟨0, 1, 0, -1, 2, ?_, by decide, ?_⟩
  · norm_num [cubicDiscriminant]
  let B (n : ℕ) : Set (ℝ × ℝ) :=
    Ioc ((2 : ℝ)^n) (2 * (2 : ℝ)^n) ×ˢ Ioo 0 (2 * (2 : ℝ)^n)⁻¹
  have hone (n : ℕ) : 1 ≤ (2 : ℝ)^n := one_le_pow₀ (by norm_num)
  have hdis : Pairwise (Disjoint on B) := by
    intro i j hij
    change Disjoint (B i) (B j)
    rw [Set.disjoint_left]
    intro p hi hj
    have hh {a b : ℕ} (h : a < b) : 2 * (2 : ℝ)^a ≤ 2^b := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_of_lt h)
      rwa [pow_succ, mul_comm] at this
    rcases lt_or_gt_of_ne hij with h | h
    · exact not_lt_of_ge (hi.1.2.trans (hh h)) hj.1.1
    · exact not_lt_of_ge (hj.1.2.trans (hh h)) hi.1.1
  have hvol (n : ℕ) : volume (B n) = ENNReal.ofReal (1 / 2) := by
    have hp : 0 < (2 : ℝ)^n := by positivity
    change (volume.prod volume) (_ ×ˢ _) = _
    rw [Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo, sub_zero,
      ← ENNReal.ofReal_mul (by linarith : 0 ≤ 2 * (2 : ℝ)^n - 2^n)]
    congr 1
    field_simp
    <;> ring
  have hsub : (⋃ n, B n) ⊆ {p : ℝ × ℝ |
      0 < |cubic 0 1 0 (-1) p.1 (p.2 ^ 2)| ∧
      |cubic 0 1 0 (-1) p.1 (p.2 ^ 2)| ≤ 1} := by
    intro p hp
    rcases mem_iUnion.mp hp with ⟨n, hn⟩
    rcases p with ⟨x,y⟩
    obtain ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩⟩ := hn
    have ht : 0 < 2 * (2 : ℝ)^n := by positivity
    have hx1 : 1 < x := (hone n).trans_lt hx
    have hx0 : 0 < x := by linarith
    have hy1 : y < 1 := by
      have hh : (2 * (2 : ℝ)^n)⁻¹ ≤ (1 : ℝ)⁻¹ :=
        (inv_le_inv₀ ht (by norm_num)).2 (by linarith [hone n])
      simpa using hy'.trans_le hh
    have hxy : x * y ≤ 1 := by
      have := mul_le_mul hx' hy'.le hy.le ht.le
      rwa [mul_inv_cancel₀ ht.ne'] at this
    have hpos : 0 < x^2 * y^2 - (y^2)^3 := by
      have hfac : 0 < y^2 * (x - y^2) * (x + y^2) := by
        have hyy : y^2 < 1 := by nlinarith [mul_pos hy (sub_pos.mpr hy1)]
        exact mul_pos (mul_pos (by positivity) (by linarith)) (by positivity)
      convert hfac using 1 <;> ring
    have hbound : x^2 * y^2 - (y^2)^3 ≤ 1 :=
      (sub_le_self _ (by positivity)).trans (by rw [← mul_pow]; exact pow_le_one₀ (by positivity) hxy)
    have hc : cubic 0 1 0 (-1) x (y^2) = x^2 * y^2 - (y^2)^3 := by
      norm_num [cubic, sub_eq_add_neg]
    change 0 < |cubic 0 1 0 (-1) x (y^2)| ∧ |cubic 0 1 0 (-1) x (y^2)| ≤ 1
    rw [hc, abs_of_pos hpos]
    exact ⟨hpos, hbound⟩
  have hu : volume (⋃ n, B n) = ⊤ := by
    rw [measure_iUnion hdis fun _ => measurableSet_Ioc.prod measurableSet_Ioo]
    simp_rw [hvol]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (by positivity)
  exact top_unique (hu ▸ measure_mono hsub)
