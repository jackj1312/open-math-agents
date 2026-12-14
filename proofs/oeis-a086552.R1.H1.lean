import OMAReductions.R_oeis_a086552_R1
import Mathlib

/-! For each `n` with `1 ≤ n ≤ 25` an explicit prime `q ≥ 3` is given such that
`2 ^ (n - 1) * q - 1` is prime. Primality is checked by a trial-division function `noDiv`
evaluated in the kernel, together with its soundness lemma `prime_of_noDiv`. -/

namespace OMA.P_oeis_a086552_R1_H1

/-- Trial division by `d, d+1, …` while `d * d ≤ p`, for at most `fuel` steps. -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d => if p < d * d then true else if p % d = 0 then false else noDiv p fuel (d + 1)

theorem noDiv_sound (p : ℕ) : ∀ fuel d, noDiv p fuel d = true →
    ∀ m, d ≤ m → m < d + fuel → m * m ≤ p → ¬ m ∣ p := by
  intro fuel
  induction fuel with
  | zero => intro d _ m h1 h2; omega
  | succ n ih =>
    intro d h m hdm hmd hmm hdvd
    simp only [noDiv] at h
    split at h
    · rename_i hlt
      have := Nat.mul_le_mul hdm hdm
      omega
    · split at h
      · exact absurd h (by simp)
      · rename_i hmod
        rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
        · exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (d + 1) h m hlt (by omega) hmm hdvd

theorem prime_of_noDiv {p fuel : ℕ} (hp : 2 ≤ p) (hf : p < (2 + fuel) * (2 + fuel))
    (h : noDiv p fuel 2 = true) : p.Prime := by
  by_contra hnp
  have hm := Nat.minFac_sq_le_self (by omega) hnp
  have h2 : 2 ≤ p.minFac := (Nat.minFac_prime (by omega)).two_le
  have hlt : p.minFac < 2 + fuel := by
    by_contra hc
    have := Nat.mul_le_mul (not_lt.mp hc) (not_lt.mp hc)
    rw [sq] at hm
    omega
  exact noDiv_sound p fuel 2 h p.minFac h2 hlt (by rw [sq] at hm; exact hm) (Nat.minFac_dvd p)

theorem pr (p : ℕ) (h : 2 ≤ p ∧ p < (2 + 40000) * (2 + 40000) ∧ noDiv p 40000 2 = true) : p.Prime :=
  prime_of_noDiv h.1 h.2.1 h.2.2

end OMA.P_oeis_a086552_R1_H1

open OMA.P_oeis_a086552_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a086552_R1.H1 := by
  intro n hn1 hn25
  interval_cases n <;> first
    | (refine ⟨3, pr _ ?_, ?_, pr _ ?_⟩ <;> decide +kernel)
    | (refine ⟨7, pr _ ?_, ?_, pr _ ?_⟩ <;> decide +kernel)
    | (refine ⟨5, pr _ ?_, ?_, pr _ ?_⟩ <;> decide +kernel)
    | (refine ⟨31, pr _ ?_, ?_, pr _ ?_⟩ <;> decide +kernel)
    | (refine ⟨79, pr _ ?_, ?_, pr _ ?_⟩ <;> decide +kernel)
    | (refine ⟨17, pr _ ?_, ?_, pr _ ?_⟩ <;> decide +kernel)
    | (refine ⟨61, pr _ ?_, ?_, pr _ ?_⟩ <;> decide +kernel)
    | (refine ⟨83, pr _ ?_, ?_, pr _ ?_⟩ <;> decide +kernel)
    | (refine ⟨13, pr _ ?_, ?_, pr _ ?_⟩ <;> decide +kernel)
