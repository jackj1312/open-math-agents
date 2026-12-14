import OMAReductions.R_oeis_a252477_R1_H2_R1
import Mathlib

/-!
# oeis-a252477.R1.H2.R1.H2: a prime within 14 above every prime in [52, 188]

Case split on x; thirteen primes spaced at most 14 apart supply a witness for every x in the band.
-/

theorem OMA.solution : OMA.R_oeis_a252477_R1_H2_R1.H2 := by
  intro x h1 h2 hp
  interval_cases x <;> first
    | (refine ⟨59, ?_⟩; norm_num; done)
    | (refine ⟨73, ?_⟩; norm_num; done)
    | (refine ⟨83, ?_⟩; norm_num; done)
    | (refine ⟨97, ?_⟩; norm_num; done)
    | (refine ⟨109, ?_⟩; norm_num; done)
    | (refine ⟨113, ?_⟩; norm_num; done)
    | (refine ⟨127, ?_⟩; norm_num; done)
    | (refine ⟨139, ?_⟩; norm_num; done)
    | (refine ⟨151, ?_⟩; norm_num; done)
    | (refine ⟨163, ?_⟩; norm_num; done)
    | (refine ⟨173, ?_⟩; norm_num; done)
    | (refine ⟨181, ?_⟩; norm_num; done)
    | (refine ⟨191, ?_⟩; norm_num; done)
