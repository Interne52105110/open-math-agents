import OMAStatements.S_mo_139422

/-! Multiplication by the unit `v = ∏ h, u h`. Reindexing the product by `h ↦ g * h` and using
the cocycle relation gives `v = u g ^ |G| * g • v`, which is the required identity. -/

theorem OMA.solution : type_of% @OMA.S_mo_139422.main := by
  intro G R _ _ _ _ u hu
  refine ⟨.smulOfUnit (∏ h, u h), fun g r => ?_⟩
  change ((∏ h, u h : Rˣ) : R) * g • r = _ * g • (((∏ h, u h : Rˣ) : R) * r)
  rw [smul_mul', ← mul_assoc, Units.coe_prod, Finset.smul_prod', ← Finset.card_univ,
    ← Finset.prod_const, ← Finset.prod_mul_distrib]
  simp_rw [← hu]
  exact congrArg (· * g • r) (Equiv.prod_comp (Equiv.mulLeft g) fun h => (u h : R)).symm
