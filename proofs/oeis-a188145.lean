import OMAStatements.S_oeis_a188145
import Mathlib

namespace OMA.Aux188145

theorem pf1 : (4748929206 : ℕ).primeFactors = {2, 3, 7, 37, 1669, 1831} := by
  have e : (4748929206 : ℕ) = 2 * (3 * (7 * (37 * (1669 * 1831)))) := by norm_num
  rw [e, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    (by norm_num : Nat.Prime 2).primeFactors, (by norm_num : Nat.Prime 3).primeFactors, (by norm_num : Nat.Prime 7).primeFactors, (by norm_num : Nat.Prime 37).primeFactors,
    (by norm_num : Nat.Prime 1669).primeFactors, (by norm_num : Nat.Prime 1831).primeFactors]
  decide

theorem fac1 (p : ℕ) (hp : p ∈ ({2, 3, 7, 37, 1669, 1831} : Finset ℕ)) :
    (4748929206 : ℕ).factorization p = 1 := by
  have e : (4748929206 : ℕ) = 2 * (3 * (7 * (37 * (1669 * 1831)))) := by norm_num
  rw [e, Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.factorization_mul (by norm_num) (by norm_num),
    (by norm_num : Nat.Prime 2).factorization, (by norm_num : Nat.Prime 3).factorization, (by norm_num : Nat.Prime 7).factorization, (by norm_num : Nat.Prime 37).factorization,
    (by norm_num : Nat.Prime 1669).factorization, (by norm_num : Nat.Prime 1831).factorization]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Finsupp.single_apply]

theorem pf2 : (4769647901 : ℕ).primeFactors = {347, 709, 19387} := by
  have e : (4769647901 : ℕ) = 347 * (709 * 19387) := by norm_num
  rw [e, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    (by norm_num : Nat.Prime 347).primeFactors, (by norm_num : Nat.Prime 709).primeFactors, (by norm_num : Nat.Prime 19387).primeFactors]
  decide

theorem fac2 (p : ℕ) (hp : p ∈ ({347, 709, 19387} : Finset ℕ)) :
    (4769647901 : ℕ).factorization p = 1 := by
  have e : (4769647901 : ℕ) = 347 * (709 * 19387) := by norm_num
  rw [e, Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.factorization_mul (by norm_num) (by norm_num),
    (by norm_num : Nat.Prime 347).factorization, (by norm_num : Nat.Prime 709).factorization, (by norm_num : Nat.Prime 19387).factorization]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;>
    simp [Finsupp.single_apply]

theorem d1 : OMA.S_oeis_a188145.arithDeriv 4748929206 = 4769647901 := by
  unfold OMA.S_oeis_a188145.arithDeriv
  rw [Finset.sum_congr pf1 (fun p hp => by rw [fac1 p hp, one_mul])]
  decide

theorem d2 : OMA.S_oeis_a188145.arithDeriv 4769647901 = 20718695 := by
  unfold OMA.S_oeis_a188145.arithDeriv
  rw [Finset.sum_congr pf2 (fun p hp => by rw [fac2 p hp, one_mul])]
  decide

theorem np : ¬ Nat.Prime 4769647901 := by norm_num

end OMA.Aux188145

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a188145.main) := by
  intro h
  have hl : OMA.S_oeis_a188145.arithDeriv (OMA.S_oeis_a188145.arithDeriv 4748929206)
      + 4748929206 = OMA.S_oeis_a188145.arithDeriv 4748929206 := by
    rw [OMA.Aux188145.d1, OMA.Aux188145.d2]
  have hr := ((h 4748929206 (by norm_num)).mp hl).2
  rw [OMA.Aux188145.d1] at hr
  exact OMA.Aux188145.np hr
