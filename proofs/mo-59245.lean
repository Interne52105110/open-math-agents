import OMAStatements.S_mo_59245
import Mathlib

/-!
For g of positive determinant the slash action is complex linear, so it commutes with the
linear combination. Elements of H fix every f i, and every g in K is h * r with r in R,
so invariance under K reduces to invariance under R.
-/

theorem OMA.solution : type_of% @OMA.S_mo_59245.main := by
  intro H K hHK hdet R hR hcos k n f hf c
  have lin : ∀ g ∈ K, OMA.S_mo_59245.sl k g (∑ i, c i • f i) =
      ∑ i, c i • OMA.S_mo_59245.sl k g (f i) := by
    intro g hg
    have hσ : ∀ z : ℂ, UpperHalfPlane.σ g z = z := by
      intro z
      simp only [UpperHalfPlane.σ, if_pos (hdet g hg)]
      rfl
    unfold OMA.S_mo_59245.sl
    rw [SlashAction.sum_slash]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [ModularForm.smul_slash, hσ]
  have hH : ∀ h ∈ H, OMA.S_mo_59245.sl k h (∑ i, c i • f i) = ∑ i, c i • f i := by
    intro h hh
    rw [lin h (le_of_lt hHK hh)]
    exact Finset.sum_congr rfl (fun i _ => by rw [hf i h hh])
  constructor
  · intro hK r hr
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [← lin r (hR r hr), hK r (hR r hr), sub_self]
  · intro hRz g hg
    obtain ⟨h, hh, r, hr, rfl⟩ := hcos g hg
    have h1 : OMA.S_mo_59245.sl k r (∑ i, c i • f i) = ∑ i, c i • f i := by
      have := hRz r hr
      simp only [smul_sub, Finset.sum_sub_distrib] at this
      rw [lin r (hR r hr)]
      exact sub_eq_zero.mp this
    unfold OMA.S_mo_59245.sl at h1 hH ⊢
    rw [SlashAction.slash_mul, hH h hh, h1]
