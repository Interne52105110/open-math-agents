import OMAStatements.S_mo_392414
import Mathlib

/-!
Lift a basis of F through D and append a basis of ker D: this is a basis e of E indexed by
Fin m ⊕ Fin k. In it the coordinate matrix of (v, w) is block lower triangular, so
e.det (v, w) = bF.det (D ∘ v) * bK.det w. Every top form is a multiple of the basis
determinant, so the fibre volume (Ω e / τ bF) • bK.det works; it is unique because the
identity at v = the lifts of bF determines it.
-/

open Module in
theorem OMA.solution : type_of% @OMA.S_mo_392414.main := by
  intro E F _ _ _ _ _ _ D hD Ω τ hΩ hτ
  let bF := Module.finBasis ℝ F
  let bK := Module.finBasis ℝ D.ker
  choose l hl using fun i => hD (bF i)
  let e0 : Fin (finrank ℝ F) ⊕ Fin (finrank ℝ D.ker) → E := Sum.elim l (fun j => (bK j : E))
  have hker : ∀ j, D (bK j : E) = 0 := fun j => LinearMap.mem_ker.mp (bK j).2
  have hli : LinearIndependent ℝ e0 := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_sum_type] at hg
    simp only [e0, Sum.elim_inl, Sum.elim_inr] at hg
    have h1 : ∀ i, g (Sum.inl i) = 0 := by
      have := congrArg D hg
      simp only [map_add, map_sum, map_smul, hl, hker, smul_zero, Finset.sum_const_zero, add_zero,
        map_zero] at this
      exact Fintype.linearIndependent_iff.mp bF.linearIndependent _ this
    have h2 : ∀ j, g (Sum.inr j) = 0 := by
      simp only [h1, zero_smul, Finset.sum_const_zero, zero_add] at hg
      refine Fintype.linearIndependent_iff.mp bK.linearIndependent _ ?_
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero]
      exact hg
    intro a
    cases a with
    | inl i => exact h1 i
    | inr j => exact h2 j
  have hcard : Fintype.card (Fin (finrank ℝ F) ⊕ Fin (finrank ℝ D.ker)) = finrank ℝ E := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      ← LinearMap.finrank_range_add_finrank_ker D, LinearMap.range_eq_top.mpr hD, finrank_top]
  let e : Basis (Fin (finrank ℝ F) ⊕ Fin (finrank ℝ D.ker)) ℝ E :=
    Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' hcard).ge
  have he : ∀ a, e a = e0 a := fun a => by rw [Basis.coe_mk]
  have hrepl : ∀ x i, e.repr x (Sum.inl i) = bF.repr (D x) i := by
    intro x i
    have : e.coord (Sum.inl i) = (bF.coord i).comp D := by
      refine e.ext fun a => ?_
      rw [LinearMap.comp_apply, Basis.coord_apply, Basis.coord_apply, Basis.repr_self, he]
      cases a with
      | inl i' => simp [e0, hl, Finsupp.single_apply]
      | inr j => simp [e0, hker]
    exact LinearMap.congr_fun this x
  have hrepl0 : ∀ (y : D.ker) i, e.repr (y : E) (Sum.inl i) = 0 := by
    intro y i
    rw [hrepl, LinearMap.mem_ker.mp y.2, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  have hrepr : ∀ (y : D.ker) j, e.repr (y : E) (Sum.inr j) = bK.repr y j := by
    intro y j
    have : (e.coord (Sum.inr j)).comp D.ker.subtype = bK.coord j := by
      refine bK.ext fun a => ?_
      rw [LinearMap.comp_apply, Basis.coord_apply, Basis.coord_apply, Basis.repr_self,
        Submodule.subtype_apply]
      have : (bK a : E) = e (Sum.inr a) := by rw [he]; rfl
      rw [this, Basis.repr_self]
      simp [Finsupp.single_apply]
    exact LinearMap.congr_fun this y
  have hdet : ∀ (v : Fin (finrank ℝ F) → E) (w : Fin (finrank ℝ D.ker) → D.ker),
      e.det (Sum.elim v (fun i => (w i : E))) = bF.det (D ∘ v) * bK.det w := by
    intro v w
    rw [e.det_apply, bF.det_apply, bK.det_apply,
      ← Matrix.det_fromBlocks_zero₁₂ _ (fun i j => e.repr (v j) (Sum.inr i))]
    congr 1
    ext a b
    rcases a with i | i <;> rcases b with j | j
    · simp only [Basis.toMatrix_apply, Sum.elim_inl, hrepl]
      rfl
    · simp only [Basis.toMatrix_apply, Sum.elim_inr, hrepl0]
      rfl
    · simp only [Basis.toMatrix_apply, Sum.elim_inl]
      rfl
    · simp only [Basis.toMatrix_apply, Sum.elim_inr, hrepr]
      rfl
  have hΩx : ∀ x, Ω x = Ω e * e.det x := fun x => DFunLike.congr_fun (Ω.eq_smul_basis_det e) x
  have hτx : ∀ u, τ u = τ bF * bF.det u := fun u => DFunLike.congr_fun (τ.eq_smul_basis_det bF) u
  have hc : Ω e ≠ 0 := by
    intro h
    apply hΩ
    rw [Ω.eq_smul_basis_det e, h, zero_smul]
  have ht : τ bF ≠ 0 := by
    intro h
    apply hτ
    rw [τ.eq_smul_basis_det bF, h, zero_smul]
  have ht' : τ bF * (τ bF)⁻¹ = 1 := mul_inv_cancel₀ ht
  refine ⟨(Ω e / τ bF) • bK.det, ⟨?_, ?_⟩, ?_⟩
  · intro h
    have h1 := DFunLike.congr_fun h (⇑bK)
    rw [AlternatingMap.smul_apply, Basis.det_self, smul_eq_mul, mul_one,
      AlternatingMap.zero_apply] at h1
    exact div_ne_zero hc ht h1
  · intro v w
    rw [hΩx, hτx, hdet, AlternatingMap.smul_apply, smul_eq_mul]
    linear_combination (-(Ω e * bF.det (D ∘ v) * bK.det w)) * ht'
  · rintro fV ⟨-, hfV⟩
    ext w
    have h1 := hfV l w
    have hDl : D ∘ l = bF := funext hl
    rw [hΩx, hdet, hDl, bF.det_self] at h1
    rw [AlternatingMap.smul_apply, smul_eq_mul]
    linear_combination (-(τ bF)⁻¹) * h1 - (fV w) * ht'
