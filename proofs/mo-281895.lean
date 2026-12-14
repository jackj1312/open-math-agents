import OMAStatements.S_mo_281895

open OMA.S_mo_281895

namespace OMA.P_mo_281895

def f : ENat →o Prop where
  toFun x := x = ⊤
  monotone' := by
    intro x y hxy (hx : x = ⊤)
    subst hx
    exact top_le_iff.mp hxy

def g (k : ℕ) : ENat →o Prop where
  toFun x := (k : ENat) < x
  monotone' := by
    intro x y hxy hx
    exact lt_of_lt_of_le hx hxy

lemma pres_g (k : ℕ) : Pres (g k) := by
  intro s _ _ a ha
  refine ⟨?_, fun p hp hka => ?_⟩
  · rintro p ⟨x, hx, rfl⟩
    exact (g k).monotone (ha.1 hx)
  · obtain ⟨c, hc, hkc⟩ := (lt_isLUB_iff ha).mp hka
    exact hp ⟨c, hc, rfl⟩ hkc

lemma f_le_g (k : ℕ) : f ≤ g k := by
  intro x (hx : x = ⊤)
  subst hx
  exact ENat.coe_lt_top k

lemma lub_range : IsLUB (Set.range (fun n : ℕ => (n : ENat))) ⊤ := by
  refine ⟨fun _ _ => le_top, fun b hb => ?_⟩
  by_contra hne
  obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp (mt top_le_iff.mpr hne)
  have h2 : m + 1 ≤ m := Nat.cast_le.mp (hb ⟨m + 1, rfl⟩)
  omega

end OMA.P_mo_281895

open OMA.P_mo_281895

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281895.main) := by
  intro h
  obtain ⟨r, hr, hfr, hmin⟩ := h ENat Prop OMA.P_mo_281895.f
  have hne : (Set.range (fun n : ℕ => (n : ENat))).Nonempty := ⟨_, 0, rfl⟩
  refine (hr _ hne ?_ ⊤ lub_range).2 ?_ (hfr ⊤ (rfl : (⊤ : ENat) = ⊤))
  · intro x hx y hy
    rcases le_total x y with hxy | hxy
    · exact ⟨y, hy, hxy, le_rfl⟩
    · exact ⟨x, hx, le_rfl, hxy⟩
  · rintro p ⟨x, ⟨n, rfl⟩, rfl⟩ hn
    exact lt_irrefl (n : ENat) (hmin (g n) (pres_g n) (f_le_g n) _ hn)
