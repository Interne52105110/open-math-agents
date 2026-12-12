import OMAStatements.S_mo_360559
import Mathlib

/-!
Evaluate a quartic character on the lower left entry, extending it by zero.
Left and right diagonal multiplication then act by inverse characters.
-/

open OMA.S_mo_360559 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360559.main) := by
  intro H
  let c : F5 → ℂ := fun t =>
    if t = 0 then 0 else if t = 1 then 1 else if t = 2 then Complex.I
    else if t = 3 then -Complex.I else -1
  have h0 : c 0 = 0 := by unfold c; rw [if_pos rfl]
  have hc : c 1 = 1 := by unfold c; rw [if_neg (by decide), if_pos rfl]
  have h2 : c 2 = Complex.I := by
    unfold c
    rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
  have h3 : c 3 = -Complex.I := by
    unfold c
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
  have h4 : c 4 = -1 := by
    unfold c
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  have cases5 : ∀ x : F5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
  have hm (x y : F5) : c (x*y) = c x * c y := by
    rcases cases5 x with rfl | rfl | rfl | rfl | rfl <;>
      rcases cases5 y with rfl | rfl | rfl | rfl | rfl <;>
      simp [h0, hc, h2, h3, h4, Complex.I_mul_I,
        show (2 : F5) * 2 = 4 by decide, show (2 : F5) * 3 = 1 by decide,
        show (2 : F5) * 4 = 3 by decide, show (3 : F5) * 2 = 1 by decide,
        show (3 : F5) * 3 = 4 by decide, show (3 : F5) * 4 = 2 by decide,
        show (4 : F5) * 2 = 3 by decide, show (4 : F5) * 3 = 2 by decide,
        show (4 : F5) * 4 = 1 by decide]
  let χ : F5ˣ →* ℂˣ := {
    toFun := fun t => ⟨c t, c ↑t⁻¹, by rw [← hm, t.mul_inv, hc], by rw [← hm, t.inv_mul, hc]⟩
    map_one' := Units.ext hc
    map_mul' := fun x y => Units.ext (hm x y) }
  let Λ : F5ˣ →* ℂˣ := χ⁻¹
  let f : SL2F5 → ℂ := fun g => c (g.val 1 0)
  have hi : InParabolicRes Λ f := by
    constructor
    · intro t x g
      change c (((borelElem t x).val * g.val) 1 0) = c ↑t⁻¹ * c (g.val 1 0)
      simp [borelElem, Matrix.mul_apply, Fin.sum_univ_two, hm]
    · intro x g
      change c ((g.val * (unipElem x).val) 1 0) = c (g.val 1 0)
      simp [unipElem, borelElem, Matrix.mul_apply, Fin.sum_univ_two]
  have hn : ∃ g : SL2F5, f g ≠ 0 := by
    refine ⟨⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩, ?_⟩
    change c 1 ≠ 0
    rw [hc]
    exact one_ne_zero
  have ht (t : F5ˣ) (g : SL2F5) : f (g * torusElem t) = (χ t : ℂ) * f g := by
    change c ((g.val * (torusElem t).val) 1 0) = c t * c (g.val 1 0)
    simp [torusElem, borelElem, Matrix.mul_apply, Fin.sum_univ_two, hm, mul_comm]
  let t : F5ˣ := ⟨2, 3, by decide, by decide⟩
  have he := congrArg (fun ψ : F5ˣ →* ℂˣ => (ψ t : ℂ)) (H Λ χ f hi hn ht)
  change c 2 = c 3 at he
  rw [h2, h3] at he
  have him := congrArg Complex.im he
  norm_num at him
