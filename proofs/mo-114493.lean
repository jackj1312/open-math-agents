import OMAStatements.S_mo_114493
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_114493.main) := by
  intro h
  have hz0 (z) (hz : z ∈ Metric.ball (0 : Fin 2 → ℂ) 1) : ‖z 0‖ < 1 :=
    (norm_le_pi_norm z 0).trans_lt (mem_ball_zero_iff.mp hz)
  obtain ⟨g, hg, hsum⟩ := h 2 le_rfl 1 (fun _ z => 1 - z 0)
    (fun _ => ⟨by fun_prop, 2, fun z hz =>
      (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hz0 z hz])⟩)
    (fun z hz => ⟨0, by
      intro h0
      have h1 := hz0 z hz
      have h2 : z 0 = 1 := by linear_combination -h0
      simp [h2] at h1⟩)
  obtain ⟨-, M, hM⟩ := hg 0
  set c : ℝ := 2 * (max M 0 + 1) with hc
  have hcpos : 0 < c := by linarith [le_max_right M 0]
  have hcM : M < c := by linarith [le_max_left M 0, le_max_right M 0]
  set t : ℝ := 1 - 1 / c with ht
  have hc1 : 1 < c := by linarith [le_max_right M 0]
  have h1c : 1 / c < 1 := (div_lt_one hcpos).2 hc1
  have h1cpos : 0 < 1 / c := by positivity
  have htabs : |t| < 1 := by rw [abs_lt]; constructor <;> linarith
  let z : Fin 2 → ℂ := fun i => if i = 0 then (t : ℂ) else 0
  have hz : z ∈ Metric.ball (0 : Fin 2 → ℂ) 1 := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
    intro i
    fin_cases i
    · simp [z, Complex.norm_real]; exact htabs
    · simp [z]
  have hs := hsum z hz
  simp only [Fin.sum_univ_one] at hs
  rw [show z 0 = (t : ℂ) by simp [z]] at hs
  have hn := congrArg norm hs
  rw [norm_mul, norm_one] at hn
  have hnorm : ‖(1 : ℂ) - (t : ℂ)‖ = 1 / c := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith), ht]
    ring
  rw [hnorm] at hn
  have hgz : ‖g 0 z‖ = c := by
    field_simp at hn
    linarith
  linarith [hM z hz]
