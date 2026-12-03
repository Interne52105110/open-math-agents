import OMAStatements.S_arxiv_2105_00737
import Mathlib

/-!
The two interaction terms are equal mode by mode: they only differ by the order of the integer
factors `m` and `n` inside a product. So the difference is the zero family, whose sum is zero,
and the two series are the same series.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_00737.main := by
  intro n m a b α κ t x y _ _ _ _ _ _ first second
  have h : ∀ modes, first modes = second modes := by
    intro modes
    show OMA.S_arxiv_2105_00737.interaction n m a b α κ t x y m n modes
      = OMA.S_arxiv_2105_00737.interaction n m a b α κ t x y n m modes
    simp only [OMA.S_arxiv_2105_00737.interaction]
    ring
  have hfun : (fun modes => first modes - second modes) = fun _ => 0 := by
    funext modes
    rw [h modes, sub_self]
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact hasSum_zero
  · have h2 : first = second := funext h
    rw [h2, sub_self]
