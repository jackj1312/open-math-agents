import OMAStatements.S_mo_180697

open OMA.S_mo_180697

theorem OMA.solution : type_of% @OMA.S_mo_180697.main := by
  intro p hp hp4 A hA
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hex : ∃ r : ZMod p, ¬ IsSquare r := by
    by_contra h
    push_neg at h
    have hsurj : Function.Surjective (fun x : ZMod p => x * x) := fun y =>
      Exists.imp (fun _ => Eq.symm) (h y)
    have hinj : Function.Injective (fun x : ZMod p => x * x) :=
      Finite.injective_iff_surjective.mpr hsurj
    have h1 : (1 : ZMod p) = -1 := hinj (by ring)
    have h2 : (2 : ZMod p) = 0 := by linear_combination h1
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have := Nat.le_of_dvd (by decide) hdvd
    have := hp.two_le
    omega
  obtain ⟨r, hr⟩ := hex
  have hr0 : r ≠ 0 := fun h0 => hr ⟨0, by simp [h0]⟩
  have hinj : Function.Injective (fun x : A × A => (x.1 : ZMod p) + r * (x.2 : ZMod p)) := by
    rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ heq
    dsimp only at heq
    have hdiff : a₁ - a₂ = r * (b₂ - b₁) := by linear_combination heq
    by_cases hb : b₁ = b₂
    · subst hb
      have ha : a₁ = a₂ := by linear_combination heq
      subst ha
      rfl
    · have hb_ne : b₂ - b₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
      have ha : a₁ ≠ a₂ := fun ha_eq =>
        mul_ne_zero hr0 hb_ne (by rw [← hdiff, ha_eq, sub_self])
      obtain ⟨u, hu⟩ := hA a₁ ha₁ a₂ ha₂ ha
      obtain ⟨v, hv⟩ := hA b₂ hb₂ b₁ hb₁ (Ne.symm hb)
      have hv0 : v ≠ 0 := fun hv0 => hb_ne (by rw [hv, hv0, mul_zero])
      have hrv : r * (v * v) = u * u := by rw [← hv, ← hdiff, hu]
      have hreq : r = (u / v) * (u / v) := by
        field_simp [hv0]
        linear_combination hrv
      exact absurd ⟨u / v, hreq⟩ hr
  simpa [Fintype.card_prod, Fintype.card_coe, ZMod.card, sq] using
    Fintype.card_le_of_injective _ hinj
