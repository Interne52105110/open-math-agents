import OMAStatements.S_arxiv_2006_03013
import Mathlib

/-!
Let E₀ be e as an element of the left ideal He. For g linear, g E₀ = g (e • E₀) = e • g E₀
lies in eM. Conversely an element m of eM satisfies e • m = m and gives the map y ↦ y • m.
Every y in He satisfies y • E₀ = y, so the two constructions are inverse additive bijections,
hence a ℤ-linear equivalence.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_03013.main := by
  intro H M _ _ _ e he
  let E₀ : (OMA.S_arxiv_2006_03013.rightMul e).range := ⟨e, ⟨1, one_mul e⟩⟩
  have hmem : ∀ g : (OMA.S_arxiv_2006_03013.rightMul e).range →ₗ[H] M,
      g E₀ ∈ OMA.S_arxiv_2006_03013.idemImage (M := M) e := by
    intro g
    refine LinearMap.mem_range.mpr ⟨g E₀, ?_⟩
    change e • g E₀ = g E₀
    rw [← map_smul g e E₀]
    congr 1
    exact Subtype.ext he
  have he' : ∀ m : OMA.S_arxiv_2006_03013.idemImage (M := M) e, e • (m : M) = m := by
    intro m
    obtain ⟨m', hm'⟩ := LinearMap.mem_range.mp m.2
    change e • m' = (m : M) at hm'
    rw [← hm', smul_smul, he]
  have hy : ∀ y : (OMA.S_arxiv_2006_03013.rightMul e).range, (y : H) • E₀ = y := by
    rintro ⟨y, x, rfl⟩
    apply Subtype.ext
    change x * e * e = x * e
    rw [mul_assoc, he]
  let φ : ((OMA.S_arxiv_2006_03013.rightMul e).range →ₗ[H] M) ≃+
      OMA.S_arxiv_2006_03013.idemImage (M := M) e :=
    { toFun := fun g => ⟨g E₀, hmem g⟩
      invFun := fun m => (LinearMap.toSpanSingleton H M (m : M)).comp
        (OMA.S_arxiv_2006_03013.rightMul e).range.subtype
      left_inv := fun g => LinearMap.ext fun y => by
        change (y : H) • g E₀ = g y
        rw [← map_smul g (y : H) E₀, hy]
      right_inv := fun m => Subtype.ext (he' m)
      map_add' := fun _ _ => Subtype.ext rfl }
  exact ⟨φ.toIntLinearEquiv, fun _ => rfl⟩
