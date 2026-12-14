import OMAStatements.S_mo_308307
import Mathlib

open OMA.S_mo_308307 (det2 edge IsSmoothUnitEdgePolygon)

theorem OMA.solution : type_of% @OMA.S_mo_308307.main := by
  intro h
  obtain ⟨v, hv⟩ := h 5 (by omega)
  dsimp only [IsSmoothUnitEdgePolygon] at hv
  have hdet := hv.2.2.2
  have z0 : (0 : ZMod 5) + 1 = 1 := by decide
  have z1 : (1 : ZMod 5) + 1 = 2 := by decide
  have z2 : (2 : ZMod 5) + 1 = 3 := by decide
  have z3 : (3 : ZMod 5) + 1 = 4 := by decide
  have z4 : (4 : ZMod 5) + 1 = 0 := by decide
  have h01 := hdet 0; rw [z0] at h01
  have h12 := hdet 1; rw [z1] at h12
  have h23 := hdet 2; rw [z2] at h23
  have h34 := hdet 3; rw [z3] at h34
  have h40 := hdet 4; rw [z4] at h40
  have hsum1 : (edge v 0).1 + (edge v 1).1 + (edge v 2).1 + (edge v 3).1 + (edge v 4).1 = 0 := by
    simp only [edge, z0, z1, z2, z3, z4, Prod.fst_sub]; ring
  have hsum2 : (edge v 0).2 + (edge v 1).2 + (edge v 2).2 + (edge v 3).2 + (edge v 4).2 = 0 := by
    simp only [edge, z0, z1, z2, z3, z4, Prod.snd_sub]; ring
  have h3_1 : (edge v 3).1 = -((edge v 0).1 + (edge v 1).1 + (edge v 2).1 + (edge v 4).1) := by linarith
  have h3_2 : (edge v 3).2 = -((edge v 0).2 + (edge v 1).2 + (edge v 2).2 + (edge v 4).2) := by linarith
  have hplucker (u w : ℤ × ℤ) :
      det2 (edge v 0) (edge v 1) * det2 u w =
        det2 u (edge v 1) * det2 (edge v 0) w - det2 w (edge v 1) * det2 (edge v 0) u := by
    simp only [det2]; ring
  set a := det2 (edge v 0) (edge v 2)
  set b := det2 (edge v 4) (edge v 1)
  have h03 : det2 (edge v 0) (edge v 3) = -a := by
    have hs : det2 (edge v 0) (edge v 3) + det2 (edge v 0) (edge v 1) +
        a - det2 (edge v 4) (edge v 0) = 0 := by
      simp only [a, det2, h3_1, h3_2]; ring
    linarith
  have h31 : det2 (edge v 3) (edge v 1) = -b := by
    have hs : det2 (edge v 3) (edge v 1) + det2 (edge v 0) (edge v 1) -
        det2 (edge v 1) (edge v 2) + b = 0 := by
      simp only [b, det2, h3_1, h3_2]; ring
    linarith
  have h21 : det2 (edge v 2) (edge v 1) = -1 := by
    simp only [det2] at h12 ⊢; linarith
  have h04 : det2 (edge v 0) (edge v 4) = -1 := by
    simp only [det2] at h40 ⊢; linarith
  have hp23 := hplucker (edge v 2) (edge v 3)
  rw [h01, h23, h21, h03, h31] at hp23
  have hp34 := hplucker (edge v 3) (edge v 4)
  rw [h01, h34, h31, h04, h03] at hp34
  have hab : a = b := by linarith
  rw [← hab] at hp23
  obtain ⟨k, hk⟩ := Int.even_mul_succ_self a
  rw [mul_add, mul_one] at hk
  have : a * a + a = 1 := by linarith
  omega
