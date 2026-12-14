import OMAStatements.S_mo_151489
import Mathlib

open scoped PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_151489.main := by
  dsimp only
  rintro ⟨P, Q, hQ0, hQF⟩
  let F : ℂ⟦X⟧ := PowerSeries.mk fun n => if n.Prime then 1 else 0
  let d : ℕ := max Q.natDegree P.natDegree + 1
  let M : ℕ := (d + 2).factorial
  have hcomp : ∀ m, M + 2 ≤ m → m ≤ M + d + 2 → ¬ m.Prime := by
    intro m hm1 hm2 hmp
    have hdvd : m - M ∣ m := by
      have h' : m - M ∣ M + (m - M) :=
        Nat.dvd_add (Nat.dvd_factorial (by omega) (by omega)) dvd_rfl
      rwa [show M + (m - M) = m by omega] at h'
    have hMpos : 0 < M := Nat.factorial_pos (d + 2)
    rcases hmp.eq_one_or_self_of_dvd (m - M) hdvd with h1 | h2 <;> omega
  let p : ℕ := Nat.find (Nat.exists_infinite_primes (M + 2))
  have hp_spec : M + 2 ≤ p ∧ p.Prime := Nat.find_spec (Nat.exists_infinite_primes (M + 2))
  have hp_ge : M + d + 3 ≤ p := by
    by_contra hlt
    exact hcomp p hp_spec.1 (by omega) hp_spec.2
  have hnot_prime : ∀ k, 1 ≤ k → k ≤ d → ¬ (p - k).Prime := by
    intro k hk1 hk2 hpk
    exact Nat.find_min (Nat.exists_infinite_primes (M + 2)) (by omega : p - k < p) ⟨by omega, hpk⟩
  have hcoeff := congr_arg (PowerSeries.coeff p) hQF
  rw [PowerSeries.coeff_mul] at hcoeff
  have hsum :
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal p,
          (PowerSeries.coeff kl.1) (Q : ℂ⟦X⟧) * (PowerSeries.coeff kl.2) F =
        Q.coeff 0 := by
    rw [Finset.sum_eq_single (0, p)]
    · simp [F, hp_spec.2]
    · intro kl hkl hne
      have hadd : kl.1 + kl.2 = p := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
      have hk1 : 1 ≤ kl.1 := by
        by_contra h0
        exact hne (Prod.ext (show kl.1 = 0 by omega) (show kl.2 = p by omega))
      by_cases hle : kl.1 ≤ d
      · have hkl2 : kl.2 = p - kl.1 := by omega
        have hnp : ¬ kl.2.Prime := by
          rw [hkl2]
          exact hnot_prime kl.1 hk1 hle
        simp [F, hnp]
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (show Q.natDegree < kl.1 by omega)]
    · intro hnot
      exfalso
      exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add p))
  have hPzero : (PowerSeries.coeff p) (P : ℂ⟦X⟧) = 0 := by
    simpa using Polynomial.coeff_eq_zero_of_natDegree_lt (show P.natDegree < p by omega)
  rw [hsum, hPzero] at hcoeff
  exact hQ0 hcoeff
