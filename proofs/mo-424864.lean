import OMAStatements.S_mo_424864
import Mathlib

/-!
A matrix `P_σ * diag d` has entries `U i j = if σ i = j then d j else 0`.  With this entry
formula, products and conjugate transposes of such matrices are again of this shape (with
`m`-th roots of unity on the diagonal), so they form a subgroup of the unitary group.  The map
`(σ, d) ↦ P_σ * diag d` from `Perm (Fin n) × (Fin n → μ_m)` is injective (the nonzero entries
recover `σ`, then `d`), so the subgroup has `n! * m ^ n` elements.
-/

theorem OMA.solution : type_of% @OMA.S_mo_424864.main := by
  intro m n hm _
  have hent : ∀ (σ : Equiv.Perm (Fin n)) (d : Fin n → ℂ) (i j : Fin n),
      (σ.permMatrix ℂ * Matrix.diagonal d) i j = if σ i = j then d j else 0 := by
    intro σ d i j
    rw [Matrix.mul_diagonal]
    show (if j ∈ σ.toPEquiv i then (1 : ℂ) else 0) * d j = _
    rw [Equiv.toPEquiv_apply]
    by_cases h : σ i = j <;> simp [h]
  have hmem : ∀ U : Matrix (Fin n) (Fin n) ℂ, U ∈ OMA.S_mo_424864.M m n ↔
      ∃ (σ : Equiv.Perm (Fin n)) (d : Fin n → ℂ), (∀ i, d i ^ m = 1) ∧
        ∀ i j, U i j = if σ i = j then d j else 0 := by
    intro U
    constructor
    · rintro ⟨σ, d, hd, rfl⟩
      exact ⟨σ, d, hd, hent σ d⟩
    · rintro ⟨σ, d, hd, hU⟩
      refine ⟨σ, d, hd, ?_⟩
      ext i j
      rw [hU, hent]
  have hnorm : ∀ z : ℂ, z ^ m = 1 → star z * z = 1 := by
    intro z hz
    have h1 : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz (by omega)
    have := Complex.conj_mul' z
    rw [starRingEnd_apply, h1, Complex.ofReal_one, one_pow] at this
    exact this
  have hprod : ∀ (U V : Matrix (Fin n) (Fin n) ℂ) (σ τ : Equiv.Perm (Fin n)) (d e : Fin n → ℂ),
      (∀ i j, U i j = if σ i = j then d j else 0) →
      (∀ i j, V i j = if τ i = j then e j else 0) →
      ∀ i k, (U * V) i k = if τ (σ i) = k then d (τ.symm k) * e k else 0 := by
    intro U V σ τ d e hU hV i k
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
    · rw [hU, hV, if_pos rfl]
      by_cases h : τ (σ i) = k
      · rw [if_pos h, if_pos h, ← h, Equiv.symm_apply_apply]
      · rw [if_neg h, if_neg h, mul_zero]
    · intro j _ hj
      rw [hU, if_neg (Ne.symm hj), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hstar : ∀ (U : Matrix (Fin n) (Fin n) ℂ) (σ : Equiv.Perm (Fin n)) (d : Fin n → ℂ),
      (∀ i j, U i j = if σ i = j then d j else 0) →
      ∀ i j, (star U) i j = if σ.symm i = j then star (d (σ j)) else 0 := by
    intro U σ d hU i j
    rw [Matrix.star_apply, hU]
    by_cases h : σ j = i
    · rw [if_pos h, if_pos (by rw [← h, Equiv.symm_apply_apply]), h]
    · rw [if_neg h, if_neg (fun h' => h (by rw [← h', Equiv.apply_symm_apply])), star_zero]
  have hunit : ∀ U ∈ OMA.S_mo_424864.M m n, U ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    intro U hU
    obtain ⟨σ, d, hd, hU⟩ := (hmem U).1 hU
    rw [Matrix.mem_unitaryGroup_iff']
    ext i k
    rw [hprod (star U) U σ.symm σ (fun j => star (d (σ j))) d (hstar U σ d hU) hU i k]
    simp only [Equiv.apply_symm_apply, Matrix.one_apply]
    by_cases h : i = k
    · rw [if_pos h, if_pos h]
      exact hnorm _ (hd k)
    · rw [if_neg h, if_neg h]
  let H : Subgroup (Matrix.unitaryGroup (Fin n) ℂ) :=
    { carrier := {U | (U : Matrix (Fin n) (Fin n) ℂ) ∈ OMA.S_mo_424864.M m n}
      mul_mem' := by
        intro U V hU hV
        obtain ⟨σ, d, hd, hU⟩ := (hmem _).1 hU
        obtain ⟨τ, e, he, hV⟩ := (hmem _).1 hV
        exact (hmem ((U * V : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)).2
          ⟨σ.trans τ, fun k => d (τ.symm k) * e k,
            fun k => by rw [mul_pow, hd, he, one_mul], hprod _ _ σ τ d e hU hV⟩
      one_mem' :=
        (hmem 1).2 ⟨1, fun _ => 1, fun _ => one_pow m, fun i k => by rw [Matrix.one_apply]; rfl⟩
      inv_mem' := by
        intro U hU
        obtain ⟨σ, d, hd, hU⟩ := (hmem _).1 hU
        exact (hmem ((U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)).2
          ⟨σ.symm, fun j => star (d (σ j)),
            fun j => by rw [← star_pow, hd, star_one], hstar _ σ d hU⟩ }
  refine ⟨H, fun U => Iff.rfl, hunit, ?_⟩
  let e1 : ↥H ≃ ↥(OMA.S_mo_424864.M m n) :=
    { toFun := fun U => ⟨(U.1 : Matrix (Fin n) (Fin n) ℂ), U.2⟩
      invFun := fun A => ⟨⟨A.1, hunit A.1 A.2⟩, A.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hm0 : 0 < m := hm
  have hR : ∀ z : ℂ, z ∈ Polynomial.nthRootsFinset m (1 : ℂ) ↔ z ^ m = 1 :=
    fun z => Polynomial.mem_nthRootsFinset hm0 1
  have hne0 : ∀ z : ℂ, z ^ m = 1 → z ≠ 0 := by
    intro z hz h0
    rw [h0, zero_pow (by omega)] at hz
    exact zero_ne_one hz
  obtain ⟨f, hf⟩ : ∃ f : Equiv.Perm (Fin n) ×
      (Fin n → {x // x ∈ Polynomial.nthRootsFinset m (1 : ℂ)}) → Matrix (Fin n) (Fin n) ℂ,
      ∀ p, f p = p.1.permMatrix ℂ * Matrix.diagonal (fun i => ((p.2 i : ℂ))) :=
    ⟨_, fun _ => rfl⟩
  have hrange : Set.range f = OMA.S_mo_424864.M m n := by
    ext U
    constructor
    · rintro ⟨⟨σ, d⟩, rfl⟩
      exact ⟨σ, fun i => (d i : ℂ), fun i => (hR _).1 (d i).2, hf _⟩
    · rintro ⟨σ, d, hd, rfl⟩
      exact ⟨⟨σ, fun i => ⟨d i, (hR _).2 (hd i)⟩⟩, hf _⟩
  have hinj : Function.Injective f := by
    rintro ⟨σ, d⟩ ⟨τ, e⟩ h
    rw [hf, hf] at h
    have h2 : ∀ i j, (σ.permMatrix ℂ * Matrix.diagonal (fun i => (d i : ℂ))) i j =
        (τ.permMatrix ℂ * Matrix.diagonal (fun i => (e i : ℂ))) i j :=
      fun i j => congrFun (congrFun h i) j
    have hσ : σ = τ := by
      apply Equiv.ext
      intro i
      have h3 := h2 i (σ i)
      rw [hent, hent, if_pos rfl] at h3
      by_contra hne
      rw [if_neg (fun h => hne h.symm)] at h3
      exact hne0 _ ((hR _).1 (d (σ i)).2) h3
    subst hσ
    have hde : d = e := by
      funext j
      apply Subtype.ext
      have h3 := h2 (σ.symm j) j
      rw [hent, hent, if_pos (Equiv.apply_symm_apply σ j),
        if_pos (Equiv.apply_symm_apply σ j)] at h3
      exact h3
    rw [hde]
  have hcardR : Nat.card {x // x ∈ Polynomial.nthRootsFinset m (1 : ℂ)} = m := by
    rw [Nat.card_eq_finsetCard]
    exact (Complex.isPrimitiveRoot_exp m (by omega)).card_nthRootsFinset
  rw [Nat.card_congr e1, ← hrange, Nat.card_range_of_injective hinj, Nat.card_prod,
    Nat.card_perm, Nat.card_fun, hcardR, Nat.card_eq_fintype_card, Fintype.card_fin]
