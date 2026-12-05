import OMAStatements.S_mo_70461
import Mathlib

/-!
The map sending a code `c` to the constant code that returns the number of the formula
`bind (evalGraph (encode c)) φ` is computable, so the recursion hypothesis gives a code `c` whose
evaluation at `0` is the number of `θ = bind (evalGraph (encode c)) φ`. Then `evalGraph (encode c)`
is equivalent to the numeral equation for that number, so `θ` is equivalent to
`bind (eqNum (encode θ)) φ`, which is equivalent to `subst φ (encode θ)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_70461.main := by
  intro F₁ F₂ _ equiv₁ _ subst bind eqNum evalGraph hcongr hnum htrans heval hcomp hrec φ
  have hf : Computable (fun c : Nat.Partrec.Code =>
      Nat.Partrec.Code.const (Encodable.encode (bind (evalGraph (Encodable.encode c)) φ))) :=
    Nat.Partrec.Code.primrec_const.to_comp.comp
      (Computable.encode.comp ((hcomp φ).comp Computable.encode))
  obtain ⟨c, hc⟩ := hrec _ hf
  refine ⟨bind (evalGraph (Encodable.encode c)) φ, ?_⟩
  have h0 : c.eval 0 =
      Part.some (Encodable.encode (bind (evalGraph (Encodable.encode c)) φ)) := by
    rw [← hc]
    exact Nat.Partrec.Code.eval_const _ _
  have hmem : Encodable.encode (bind (evalGraph (Encodable.encode c)) φ) ∈ c.eval 0 := by
    rw [h0]
    exact Part.mem_some _
  exact htrans _ _ _ (hcongr _ _ φ (heval c _ hmem)) (hnum φ _)
