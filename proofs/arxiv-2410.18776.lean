import OMAStatements.S_arxiv_2410_18776
import Mathlib

/-!
Radial cone of a product: a pair of rays with parameters r₁, r₂ is one ray with parameter r₁ + r₂
through a convex combination point. The closure part follows from closure_prod_eq. For the normal
cone, test against (y', z) and (y, z'), and conversely split (a, b) as inl a + inr b.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_18776.main := by
  intro Y Z _ _ _ _ _ _ K L _ _ hK hL y hy z hz
  have h1 : OMA.S_arxiv_2410_18776.radial (K ×ˢ L) (y, z) =
      OMA.S_arxiv_2410_18776.radial K y ×ˢ OMA.S_arxiv_2410_18776.radial L z := by
    ext ⟨a, b⟩
    simp only [OMA.S_arxiv_2410_18776.radial, Set.mem_prod, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨y', z'⟩, ⟨hy', hz'⟩, r, hr, hv⟩
      simp only [Prod.mk_sub_mk, Prod.smul_mk, Prod.mk.injEq] at hv
      exact ⟨⟨y', hy', r, hr, hv.1⟩, ⟨z', hz', r, hr, hv.2⟩⟩
    · rintro ⟨⟨y₁, hy₁, r₁, hr₁, ha⟩, ⟨z₁, hz₁, r₂, hr₂, hb⟩⟩
      subst ha hb
      by_cases h0 : r₁ + r₂ = 0
      · have e1 : r₁ = 0 := by linarith
        have e2 : r₂ = 0 := by linarith
        refine ⟨(y, z), Set.mk_mem_prod hy hz, 0, le_refl 0, ?_⟩
        simp [e1, e2]
      · have hpos : 0 < r₁ + r₂ := lt_of_le_of_ne (add_nonneg hr₁ hr₂) (Ne.symm h0)
        have c1 : (r₁ + r₂) * (r₁ / (r₁ + r₂)) = r₁ := by field_simp
        have c2 : (r₁ + r₂) * (r₂ / (r₁ + r₂)) = r₂ := by field_simp
        refine ⟨(y + (r₁ / (r₁ + r₂)) • (y₁ - y), z + (r₂ / (r₁ + r₂)) • (z₁ - z)),
          Set.mk_mem_prod
            (hK.add_smul_sub_mem hy hy₁ ⟨by positivity, (div_le_one hpos).2 (by linarith)⟩)
            (hL.add_smul_sub_mem hz hz₁ ⟨by positivity, (div_le_one hpos).2 (by linarith)⟩),
          r₁ + r₂, hpos.le, ?_⟩
        refine Prod.ext ?_ ?_
        · simp [smul_smul, c1]
        · simp [smul_smul, c2]
  have h3 : ∀ μ : (Y × Z) →L[ℝ] ℝ,
      μ ∈ OMA.S_arxiv_2410_18776.normal (K ×ˢ L) (y, z) ↔
        μ.comp (ContinuousLinearMap.inl ℝ Y Z) ∈ OMA.S_arxiv_2410_18776.normal K y ∧
        μ.comp (ContinuousLinearMap.inr ℝ Y Z) ∈ OMA.S_arxiv_2410_18776.normal L z := by
    intro μ
    simp only [OMA.S_arxiv_2410_18776.normal, Set.mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨fun y' hy' => ?_, fun z' hz' => ?_⟩
      · have := h (y', z) (Set.mk_mem_prod hy' hz)
        simpa using this
      · have := h (y, z') (Set.mk_mem_prod hy hz')
        simpa using this
    · rintro ⟨h1, h2⟩ ⟨y', z'⟩ hm
      have hy' : y' ∈ K := hm.1
      have hz' : z' ∈ L := hm.2
      have key : (y', z') - (y, z) = ContinuousLinearMap.inl ℝ Y Z (y' - y) +
          ContinuousLinearMap.inr ℝ Y Z (z' - z) := by simp
      rw [key, map_add]
      exact add_nonpos (h1 y' hy') (h2 z' hz')
  exact ⟨h1, by rw [h1, closure_prod_eq], h3⟩
