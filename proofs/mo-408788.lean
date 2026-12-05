import OMAStatements.S_mo_408788
import Mathlib

/-!
(1) The summation action of the terminal operad models any operad on ℕ.
(2) Take x = 1. (3) Induction on the term.
(4), (5) The presentation is satisfied iff i is a two-sided inverse map.
-/

theorem OMA.solution : type_of% @OMA.S_mo_408788.main := by
  have key : ∀ (M : Type) [Monoid M] (i : M → M),
      OMA.S_mo_408788.groupPresentation.Satisfies (OMA.S_mo_408788.groupAction i) ↔
        ∀ x : M, i x * x = 1 ∧ x * i x = 1 := by
    intro M _ i
    constructor
    · intro h x
      exact ⟨h 1 OMA.S_mo_408788.GEqn.leftInv (fun _ => x),
        h 1 OMA.S_mo_408788.GEqn.rightInv (fun _ => x)⟩
    · intro h n e x
      cases e with
      | assoc => exact mul_assoc (x 0) (x 1) (x 2)
      | leftUnit => exact one_mul (x 0)
      | rightUnit => exact mul_one (x 0)
      | leftInv => exact (h (x 0)).1
      | rightInv => exact (h (x 0)).2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro P b u _
    refine ⟨fun n _ x => ∑ i, x i, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      exact Fin.sum_univ_one x
    · intro n σ _ x
      exact (Equiv.sum_comp σ x).symm
    · intro n k m e _ _ x
      show ∑ j, x j = ∑ i, ∑ j, x (e ⟨i, j⟩)
      rw [← Equiv.sum_comp e x]
      exact Fintype.sum_sigma (fun s => x (e s))
    · intro x
      exact Fin.sum_univ_two x
    · intro x
      exact Fin.sum_univ_zero x
  · rintro ⟨i, h⟩
    have := h 1
    omega
  · intro Op V W A t s a x
    induction t with
    | var v => rfl
    | app n o t ih => simp only [OMA.S_mo_408788.Term.subst, OMA.S_mo_408788.Term.eval, ih]
  · intro M _
    constructor
    · intro h
      refine ⟨fun x => ((h x).unit⁻¹ : Mˣ), (key M _).2 (fun x => ⟨(h x).val_inv_mul, (h x).mul_val_inv⟩), ?_⟩
      intro i' hi'
      funext x
      have h1 := (key M i').1 hi' x
      calc i' x = i' x * (x * ((h x).unit⁻¹ : Mˣ)) := by rw [(h x).mul_val_inv, mul_one]
        _ = (i' x * x) * ((h x).unit⁻¹ : Mˣ) := (mul_assoc _ _ _).symm
        _ = ((h x).unit⁻¹ : Mˣ) := by rw [h1.1, one_mul]
    · rintro ⟨i, hi, -⟩ x
      have h1 := (key M i).1 hi x
      exact ⟨⟨x, i x, h1.2, h1.1⟩, rfl⟩
  · intro M N _ _ f i j hi hj x
    have h1 := (key M i).1 hi x
    have h2 := (key N j).1 hj (f x)
    calc f (i x) = f (i x) * (f x * j (f x)) := by rw [h2.2, mul_one]
      _ = f (i x * x) * j (f x) := by rw [map_mul, mul_assoc]
      _ = j (f x) := by rw [h1.1, map_one, one_mul]
