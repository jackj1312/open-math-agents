import OMAStatements.S_mo_439337
import Mathlib

open scoped RealInnerProductSpace
open OMA.S_mo_439337

theorem OMA.solution : type_of% @OMA.S_mo_439337.main := by
  intro γ γ' c _hc hper hderiv
  have hγcont : Continuous γ :=
    continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  ext p
  change (∃ t : ℝ, dist p (γ t) ≤ c ∧ inner ℝ (p - γ t) (γ' t) = 0) ↔
    (∃ t : ℝ, dist p (γ t) ≤ c)
  refine ⟨fun ⟨t, ht, _⟩ => ⟨t, ht⟩, ?_⟩
  rintro ⟨t0, ht0⟩
  let f : ℝ → ℝ := fun t => dist p (γ t)
  have hfcont : Continuous f := continuous_const.dist hγcont
  have hne : (Set.Icc t0 (t0 + 1)).Nonempty :=
    ⟨t0, by constructor <;> linarith⟩
  obtain ⟨u, _, hu_minOn⟩ :=
    isCompact_Icc.exists_isMinOn hne hfcont.continuousOn
  have hu_min (v : ℝ) : f u ≤ f v := by
    obtain ⟨z, hz, hzv⟩ := (hper : Function.Periodic γ 1).exists_mem_Ico one_pos v t0
    simpa [f, hzv] using hu_minOn (Set.Ico_subset_Icc_self hz)
  have hF_global (s : ℝ) : ‖p - γ u‖ ^ 2 ≤ ‖p - γ s‖ ^ 2 := by
    simpa [pow_two, dist_eq_norm, f] using mul_self_le_mul_self dist_nonneg (hu_min s)
  have hF_local : IsLocalMin (fun r => ‖p - γ r‖ ^ 2) u :=
    Filter.Eventually.of_forall hF_global
  have hsub : HasDerivAt (fun r => p - γ r) (-(γ' u)) u := by
    simpa using (hderiv u).const_sub p
  have hFder : HasDerivAt (fun r => ‖p - γ r‖ ^ 2)
      (2 * inner ℝ (p - γ u) (-(γ' u))) u := by
    simpa using hsub.norm_sq
  exact ⟨u, (hu_min t0).trans ht0, by simpa using hF_local.hasDerivAt_eq_zero hFder⟩
