import OMAStatements.S_mo_439908
import Mathlib

/-!
First conjunct: an even injective map would identify -1 and 1.
Second conjunct: padding by zero blocks is injective and equivariant (block multiplication), and
the image of the zero set of S is the zero set of the renamed polynomials of S together with the
coordinate functions of all entries outside the top-left block.
-/

open OMA.S_mo_439908 in
theorem OMA.solution : type_of% @OMA.S_mo_439908.main := by
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hf, h⟩
    have h1 := hf (h 1)
    norm_num at h1
  · intro K V E _ src dst n m d c big
    refine ⟨?_, ?_, ?_⟩
    · intro M M' h
      funext e
      exact (Matrix.fromBlocks_inj.mp (congrFun h e)).1
    · intro M g
      funext e
      simp [pad, padBase, Matrix.fromBlocks_multiply]
    · intro S
      let ι : Coords src dst d → Coords src dst big :=
        fun x => ⟨x.1, (Sum.inl x.2.1, Sum.inl x.2.2)⟩
      refine ⟨(MvPolynomial.rename ι '' S) ∪
        {q | ∃ (e : E) (i : d (dst e) ⊕ c (dst e)) (j : d (src e) ⊕ c (src e)),
          (i.isRight = true ∨ j.isRight = true) ∧
            q = MvPolynomial.X (⟨e, (i, j)⟩ : Coords src dst big)}, ?_⟩
      have hcomp : ∀ M : Rep K src dst d, point (pad (c := c) M) ∘ ι = point M := by
        intro M
        funext x
        rfl
      have hzero : ∀ (M : Rep K src dst d) (e : E) (i : d (dst e) ⊕ c (dst e))
          (j : d (src e) ⊕ c (src e)), (i.isRight = true ∨ j.isRight = true) →
          pad (c := c) M e i j = 0 := by
        intro M e i j hij
        rcases i with i | i <;> rcases j with j | j
        · simp at hij
        all_goals rfl
      ext N
      constructor
      · rintro ⟨M, hM, rfl⟩
        intro p hp
        rcases hp with ⟨p, hp, rfl⟩ | ⟨e, i, j, hij, rfl⟩
        · rw [MvPolynomial.eval_rename, hcomp]
          exact hM p hp
        · rw [MvPolynomial.eval_X]
          exact hzero M e i j hij
      · intro hN
        have hN0 : ∀ (e : E) (i : d (dst e) ⊕ c (dst e)) (j : d (src e) ⊕ c (src e)),
            (i.isRight = true ∨ j.isRight = true) → N e i j = 0 := by
          intro e i j hij
          have h := hN _ (Or.inr ⟨e, i, j, hij, rfl⟩)
          rw [MvPolynomial.eval_X] at h
          exact h
        let M : Rep K src dst d := fun e => (N e).toBlocks₁₁
        have hNM : N = pad (c := c) M := by
          funext e
          ext i j
          rcases i with i | i <;> rcases j with j | j
          · rfl
          all_goals exact hN0 e _ _ (by simp)
        refine ⟨M, ?_, hNM.symm⟩
        intro p hp
        have h := hN _ (Or.inl ⟨p, hp, rfl⟩)
        rw [MvPolynomial.eval_rename, hNM, hcomp] at h
        exact h
