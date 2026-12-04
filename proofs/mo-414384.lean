import OMAStatements.S_mo_414384
import Mathlib

/-!
Soundness for one valuation: every atom is true, and the connectives get their classical meaning.
By induction on derivations, if all formulas on the left are true then some formula on the right is
true. The empty sequent has nothing on the right, so it is not derivable.
-/

theorem OMA.solution : type_of% @OMA.S_mo_414384.main := by
  intro h
  obtain ⟨ev, hbot, htop, hneg, hconj, hdisj⟩ : ∃ ev : OMA.S_mo_414384.F → Prop, ¬ ev .bot ∧
      ev .top ∧ (∀ a, ev (.neg a) ↔ ¬ ev a) ∧ (∀ a b, ev (.conj a b) ↔ ev a ∧ ev b) ∧
      (∀ a b, ev (.disj a b) ↔ ev a ∨ ev b) :=
    ⟨fun f => @OMA.S_mo_414384.F.rec (fun _ => Prop) (fun _ => True) False True (fun _ r => ¬ r)
      (fun _ _ r s => r ∧ s) (fun _ _ r s => r ∨ s) f,
      fun h => h, trivial, fun _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  have sound : ∀ Γ Δ, OMA.S_mo_414384.PK Γ Δ → (∀ a ∈ Γ, ev a) → ∃ b ∈ Δ, ev b := by
    intro Γ Δ hd
    induction hd with
    | bot => intro hΓ; exact absurd (hΓ _ (List.mem_singleton.mpr rfl)) hbot
    | top => intro _; exact ⟨_, List.mem_singleton.mpr rfl, htop⟩
    | id _ =>
      intro hΓ
      exact ⟨_, List.mem_singleton.mpr rfl, hΓ _ (List.mem_singleton.mpr rfl)⟩
    | exL hp _ ih => intro hΓ; exact ih (fun a ha => hΓ a (hp.mem_iff.mp ha))
    | exR hp _ ih =>
      intro hΓ
      obtain ⟨b, hb, hev⟩ := ih hΓ
      exact ⟨b, hp.mem_iff.mp hb, hev⟩
    | wkL _ ih => intro hΓ; exact ih (fun a ha => hΓ a (List.mem_cons_of_mem _ ha))
    | wkR _ ih =>
      intro hΓ
      obtain ⟨b, hb, hev⟩ := ih hΓ
      exact ⟨b, List.mem_cons_of_mem _ hb, hev⟩
    | ctrL _ ih =>
      intro hΓ
      exact ih (fun a ha => hΓ a (by simp only [List.mem_cons] at ha ⊢; tauto))
    | ctrR _ ih =>
      intro hΓ
      obtain ⟨b, hb, hev⟩ := ih hΓ
      exact ⟨b, by simp only [List.mem_cons] at hb ⊢; tauto, hev⟩
    | negL _ ih =>
      intro hΓ
      obtain ⟨b, hb, hev⟩ := ih (fun x hx => hΓ x (List.mem_cons_of_mem _ hx))
      rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd hev ((hneg _).mp (hΓ _ (List.mem_cons.mpr (Or.inl rfl))))
      · exact ⟨b, hb, hev⟩
    | @negR _ _ a _ ih =>
      intro hΓ
      by_cases ha : ev a
      · obtain ⟨b, hb, hev⟩ := ih (fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ ha) (hΓ x))
        exact ⟨b, List.mem_cons_of_mem _ hb, hev⟩
      · exact ⟨_, List.mem_cons.mpr (Or.inl rfl), (hneg a).mpr ha⟩
    | @andL₁ _ _ a b _ ih =>
      intro hΓ
      have h0 := (hconj a b).mp (hΓ _ (List.mem_cons.mpr (Or.inl rfl)))
      exact ih (fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ h0.1)
        (fun hx => hΓ x (List.mem_cons_of_mem _ hx)))
    | @andL₂ _ _ a b _ ih =>
      intro hΓ
      have h0 := (hconj a b).mp (hΓ _ (List.mem_cons.mpr (Or.inl rfl)))
      exact ih (fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ h0.2)
        (fun hx => hΓ x (List.mem_cons_of_mem _ hx)))
    | andR _ _ ih1 ih2 =>
      intro hΓ
      obtain ⟨x, hx, ex⟩ := ih1 hΓ
      obtain ⟨y, hy, ey⟩ := ih2 hΓ
      rcases List.mem_cons.mp hx with rfl | hx
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨_, List.mem_cons.mpr (Or.inl rfl), (hconj _ _).mpr ⟨ex, ey⟩⟩
        · exact ⟨y, List.mem_cons_of_mem _ hy, ey⟩
      · exact ⟨x, List.mem_cons_of_mem _ hx, ex⟩
    | @orL _ _ a b _ _ ih1 ih2 =>
      intro hΓ
      rcases (hdisj a b).mp (hΓ _ (List.mem_cons.mpr (Or.inl rfl))) with h0 | h0
      · exact ih1 (fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ h0)
          (fun hx => hΓ x (List.mem_cons_of_mem _ hx)))
      · exact ih2 (fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ h0)
          (fun hx => hΓ x (List.mem_cons_of_mem _ hx)))
    | orR₁ _ ih =>
      intro hΓ
      obtain ⟨x, hx, ex⟩ := ih hΓ
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨_, List.mem_cons.mpr (Or.inl rfl), (hdisj _ _).mpr (Or.inl ex)⟩
      · exact ⟨x, List.mem_cons_of_mem _ hx, ex⟩
    | orR₂ _ ih =>
      intro hΓ
      obtain ⟨x, hx, ex⟩ := ih hΓ
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨_, List.mem_cons.mpr (Or.inl rfl), (hdisj _ _).mpr (Or.inr ex)⟩
      · exact ⟨x, List.mem_cons_of_mem _ hx, ex⟩
    | cut _ _ ih1 ih2 =>
      intro hΓ
      obtain ⟨x, hx, ex⟩ := ih1 (fun y hy => hΓ y (List.mem_append_left _ hy))
      rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨z, hz, ez⟩ := ih2 (fun y hy => (List.mem_cons.mp hy).elim (fun e => e ▸ ex)
          (fun hy => hΓ y (List.mem_append_right _ hy)))
        exact ⟨z, List.mem_append_right _ hz, ez⟩
      · exact ⟨x, List.mem_append_left _ hx, ex⟩
  obtain ⟨b, hb, -⟩ := sound [] [] h (fun _ ha => nomatch ha)
  exact nomatch hb
