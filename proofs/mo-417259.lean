import OMAStatements.S_mo_417259
import Mathlib

/-!
Forward: keep h and read off the coordinates of F; the depth comparison in the second
view follows from c^2 + s^2 = 1. Backward: keep h and set
F a = ((P a).1, (P a).2, ((Q (h a)).2 - c * (P a).2) / s); it is continuous and injective
(by the crossing hypotheses), hence an embedding since X is compact.
-/

theorem OMA.solution : type_of% @OMA.S_mo_417259.main := by
  intro X _ _ P Q p q c s hcs hs hPc hQc hP hQ hp _
  have hs0 : s ≠ 0 := hs.ne'
  constructor
  · rintro ⟨h, F, -, h1, h2, h3, h4⟩
    have pa : ∀ a, (P a).2 = (F a).2.1 := fun a => by rw [← h1 a]
    have qa : ∀ a, (Q (h a)).2 = c * (F a).2.1 + s * (F a).2.2 := fun a => by rw [← h2 a]
    refine ⟨h, fun a => ?_, fun a b hab => ?_, fun a b hab => ?_⟩
    · rw [← h1 a, ← h2 a]
    · have e2 : (P a).2 = (P b).2 := congrArg Prod.snd (hP a b hab)
      rw [pa, pa] at e2
      have := mul_lt_mul_of_pos_left (h3 a b hab) hs
      rw [qa, qa, e2]
      linarith
    · have E : (Q (h a)).2 = (Q (h b)).2 := congrArg Prod.snd (hQ _ _ hab)
      rw [qa, qa] at E
      have key : (F a).2.1 - (F b).2.1
          = s * ((s * (F a).2.1 - c * (F a).2.2) - (s * (F b).2.1 - c * (F b).2.2)) := by
        linear_combination c * E - ((F a).2.1 - (F b).2.1) * hcs
      have := mul_pos hs (sub_pos.2 (h4 a b hab))
      rw [pa, pa]
      linarith
  · rintro ⟨h, h1, h2, h3⟩
    have hcont : Continuous
        (fun a => ((P a).1, ((P a).2, ((Q (h a)).2 - c * (P a).2) / s))) :=
      hPc.fst.prodMk (hPc.snd.prodMk
        (((hQc.comp h.continuous).snd.sub (continuous_const.mul hPc.snd)).div_const s))
    have hinj : Function.Injective
        (fun a => ((P a).1, ((P a).2, ((Q (h a)).2 - c * (P a).2) / s))) := by
      intro a b e
      by_contra hne
      simp only [Prod.mk.injEq] at e
      obtain ⟨f1, f2, e3⟩ := e
      have e1 : P a = P b := Prod.ext f1 f2
      rw [div_left_inj' hs0, e1] at e3
      rcases hp a b hne e1 with hab | hab
      · linarith [h2 a b hab]
      · linarith [h2 b a hab]
    refine ⟨h, fun a => ((P a).1, ((P a).2, ((Q (h a)).2 - c * (P a).2) / s)),
      (hcont.isClosedEmbedding hinj).isEmbedding, fun a => rfl, fun a => ?_,
      fun a b hab => ?_, fun a b hab => ?_⟩
    · refine Prod.ext (h1 a) ?_
      show c * (P a).2 + s * (((Q (h a)).2 - c * (P a).2) / s) = (Q (h a)).2
      linear_combination ((Q (h a)).2 - c * (P a).2) * mul_inv_cancel₀ hs0
    · show ((Q (h b)).2 - c * (P b).2) / s < ((Q (h a)).2 - c * (P a).2) / s
      rw [hP a b hab]
      exact div_lt_div_of_pos_right (by linarith [h2 a b hab]) hs
    · have key : ∀ y z : ℝ, s * y - c * ((z - c * y) / s) = (y - c * z) / s := by
        intro y z
        linear_combination y * s⁻¹ * hcs - s * y * mul_inv_cancel₀ hs0
      have e : (Q (h a)).2 = (Q (h b)).2 := congrArg Prod.snd (hQ _ _ hab)
      show s * (P b).2 - c * (((Q (h b)).2 - c * (P b).2) / s)
        < s * (P a).2 - c * (((Q (h a)).2 - c * (P a).2) / s)
      rw [key, key, e]
      exact div_lt_div_of_pos_right (by linarith [h3 a b hab]) hs
