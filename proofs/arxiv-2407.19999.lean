import OMAStatements.S_arxiv_2407_19999
import Mathlib

/-!
A factorization of `r` on `M × N` through a finite free module restricts to factorizations on `M`
and on `N` (compose with the inclusions and the projections). Conversely factorizations through
`R ^ n₁` and `R ^ n₂` combine into one through `R ^ n₁ × R ^ n₂`, which is `R ^ (n₁ + n₂)`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_19999.main := by
  intro R M N _ _ _ _ _ _ _ _ _
  ext r
  constructor
  · rintro ⟨n, a, b, h⟩
    exact ⟨⟨n, a.comp (LinearMap.inl R M N), (LinearMap.fst R M N).comp b,
        fun x => congrArg Prod.fst (h (x, 0))⟩,
      ⟨n, a.comp (LinearMap.inr R M N), (LinearMap.snd R M N).comp b,
        fun y => congrArg Prod.snd (h (0, y))⟩⟩
  · rintro ⟨⟨n₁, a₁, b₁, h₁⟩, ⟨n₂, a₂, b₂, h₂⟩⟩
    let e : (Fin (n₁ + n₂) → R) ≃ₗ[R] (Fin n₁ → R) × (Fin n₂ → R) :=
      (LinearEquiv.funCongrLeft R R finSumFinEquiv).trans
        (LinearEquiv.sumArrowLequivProdArrow (Fin n₁) (Fin n₂) R R)
    refine ⟨n₁ + n₂, e.symm.toLinearMap.comp (a₁.prodMap a₂),
      (b₁.prodMap b₂).comp e.toLinearMap, fun x => ?_⟩
    show (b₁.prodMap b₂) (e (e.symm ((a₁.prodMap a₂) x))) = r • x
    rw [LinearEquiv.apply_symm_apply]
    exact Prod.ext (h₁ x.1) (h₂ x.2)
