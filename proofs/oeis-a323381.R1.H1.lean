import OMAReductions.R_oeis_a323381_R1

open OMA.S_oeis_a323381 in
theorem OMA.solution : OMA.R_oeis_a323381_R1.H1 := by
  intro n h1 h2
  obtain ⟨k, rfl⟩ := h2
  have hk : k ≤ 49 := by omega
  interval_cases k <;> [
    refine ⟨-1, 0, 0, ?_⟩; refine ⟨-1, -1, 0, ?_⟩; refine ⟨-1, 0, 1, ?_⟩; refine ⟨-2, 0, 1, ?_⟩;
    refine ⟨-3, 0, 0, ?_⟩; refine ⟨-3, -1, 0, ?_⟩; refine ⟨-3, -1, 1, ?_⟩; refine ⟨-2, -2, 1, ?_⟩;
    refine ⟨-4, 0, 1, ?_⟩; refine ⟨-4, -1, 1, ?_⟩; refine ⟨-1, -1, 2, ?_⟩; refine ⟨-3, 0, 2, ?_⟩;
    refine ⟨-5, 0, 0, ?_⟩; refine ⟨-5, -1, 0, ?_⟩; refine ⟨-3, -3, 1, ?_⟩; refine ⟨-3, -2, 2, ?_⟩;
    refine ⟨-5, -2, 0, ?_⟩; refine ⟨-6, 0, 1, ?_⟩; refine ⟨-6, -1, 1, ?_⟩; refine ⟨-2, -4, 1, ?_⟩;
    refine ⟨-3, -4, 0, ?_⟩; refine ⟨-6, -2, 1, ?_⟩; refine ⟨-3, 0, 3, ?_⟩; refine ⟨-7, 0, 1, ?_⟩;
    refine ⟨-7, -1, 1, ?_⟩; refine ⟨-7, -1, 0, ?_⟩; refine ⟨-6, -3, 1, ?_⟩; refine ⟨-7, -2, 1, ?_⟩;
    refine ⟨-7, -2, 0, ?_⟩; refine ⟨-3, -5, 0, ?_⟩; refine ⟨-8, 0, 1, ?_⟩; refine ⟨-8, -1, 1, ?_⟩;
    refine ⟨-7, -3, 1, ?_⟩; refine ⟨-7, -3, 0, ?_⟩; refine ⟨-8, -2, 1, ?_⟩; refine ⟨-6, -2, 3, ?_⟩;
    refine ⟨-7, -3, 2, ?_⟩; refine ⟨-7, -1, 3, ?_⟩; refine ⟨-9, 0, 1, ?_⟩; refine ⟨-9, -1, 1, ?_⟩;
    refine ⟨-9, 0, 0, ?_⟩; refine ⟨-9, -1, 0, ?_⟩; refine ⟨-9, -2, 1, ?_⟩; refine ⟨-8, -1, 3, ?_⟩;
    refine ⟨-9, -2, 0, ?_⟩; refine ⟨-9, -2, 2, ?_⟩; refine ⟨-8, -4, 1, ?_⟩; refine ⟨-10, 0, 1, ?_⟩;
    refine ⟨-10, -1, 1, ?_⟩; refine ⟨-9, -3, 0, ?_⟩] <;> norm_num [Q]
