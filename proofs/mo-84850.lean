import OMAStatements.S_mo_84850
import Mathlib

/-!
The identity axiom always holds. For an edge `e = (u, v)` the two sides of the composition axiom
are `g u * h u * (g v * h v)⁻¹ * f e` and `g u * (g v)⁻¹ * (h u * (h v)⁻¹ * f e)`. If `G` is
commutative they agree. Conversely, fix an edge `(u, v)` (so `u ≠ v`) and, for `a b : G`, take
`g = b⁻¹` at `v` and `1` elsewhere, `h = a` at `u` and `1` elsewhere, and `f = 1`: the two sides
become `a * b` and `b * a`.
-/

open OMA.S_mo_84850 in
theorem OMA.solution : type_of% @OMA.S_mo_84850.main := by
  intro V G _ _ Γ _ hne
  constructor
  · rintro ⟨-, h⟩ a b
    obtain ⟨e⟩ := hne
    have hlt : e.val.2 ≠ e.val.1 := ne_of_lt e.property.1
    have h1 := congrFun (h (fun x => if x = e.val.2 then b⁻¹ else 1)
      (fun x => if x = e.val.1 then a else 1) (fun _ => 1)) e
    simpa [shift, hlt, hlt.symm] using h1
  · intro hc
    refine ⟨fun f => ?_, fun g h f => ?_⟩
    · funext e
      simp [shift]
    · funext e
      show g e.val.1 * h e.val.1 * (g e.val.2 * h e.val.2)⁻¹ * f e =
        g e.val.1 * (g e.val.2)⁻¹ * (h e.val.1 * (h e.val.2)⁻¹ * f e)
      have e1 : (g e.val.2 * h e.val.2)⁻¹ = (g e.val.2)⁻¹ * (h e.val.2)⁻¹ := by
        rw [mul_inv_rev]
        exact hc _ _
      have e2 : h e.val.1 * (g e.val.2)⁻¹ = (g e.val.2)⁻¹ * h e.val.1 := hc _ _
      calc g e.val.1 * h e.val.1 * (g e.val.2 * h e.val.2)⁻¹ * f e
          = g e.val.1 * (h e.val.1 * (g e.val.2)⁻¹) * (h e.val.2)⁻¹ * f e := by
            rw [e1]
            simp only [mul_assoc]
        _ = g e.val.1 * (g e.val.2)⁻¹ * (h e.val.1 * (h e.val.2)⁻¹ * f e) := by
            rw [e2]
            simp only [mul_assoc]
