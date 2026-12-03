import OMAStatements.S_mo_201108
import Mathlib

/-!
The statement is false for n = 1. Take f z = (z ^ 2) (a function into Fin 1 → ℂ), the lattice
spanned by 1 and i, and M = 1. The map f is entire and surjective, so its range is stable under
every translation, and the imaginary part of conj(p + q i) (p' + q' i) is the integer p q' - q p'.
But f is not affine: comparing z = 0, 1, 2 gives 2 = 0 in ℂ.
-/

open scoped ComplexOrder in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201108.main) := by
  intro h
  have hdiff : Differentiable ℂ (fun z : ℂ => (fun _ : Fin 1 => z ^ 2)) :=
    differentiable_pi.mpr (fun _ => differentiable_pow 2)
  have hlin : LinearIndependent ℝ
      (![fun _ => (1 : ℂ), fun _ => Complex.I] : Fin 2 → Fin 1 → ℂ) := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h0 := congrFun hst 0
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, mul_one, Pi.zero_apply] at h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp at hre him
    exact ⟨hre, him⟩
  have hspan : ∀ ℓ ∈ Submodule.span ℤ
      (Set.range (![fun _ => (1 : ℂ), fun _ => Complex.I] : Fin 2 → Fin 1 → ℂ)),
      ∃ p q : ℤ, ℓ 0 = p + q * Complex.I := by
    intro ℓ hℓ
    rw [Matrix.range_cons_cons_empty, Submodule.mem_span_pair] at hℓ
    obtain ⟨a, b, rfl⟩ := hℓ
    exact ⟨a, b, by simp⟩
  have hint : ∀ ℓ ∈ Submodule.span ℤ
      (Set.range (![fun _ => (1 : ℂ), fun _ => Complex.I] : Fin 2 → Fin 1 → ℂ)),
      ∀ ℓ' ∈ Submodule.span ℤ
      (Set.range (![fun _ => (1 : ℂ), fun _ => Complex.I] : Fin 2 → Fin 1 → ℂ)),
      ∃ m : ℤ, (dotProduct (star ℓ) ((1 : Matrix (Fin 1) (Fin 1) ℂ).mulVec ℓ')).im = m := by
    intro ℓ hℓ ℓ' hℓ'
    obtain ⟨p, q, hpq⟩ := hspan ℓ hℓ
    obtain ⟨p', q', hpq'⟩ := hspan ℓ' hℓ'
    refine ⟨p * q' - q * p', ?_⟩
    rw [Matrix.one_mulVec]
    simp only [dotProduct, Fin.sum_univ_one, Pi.star_apply, hpq, hpq']
    simp [Complex.mul_im]
    ring
  have hsurj : Set.range (fun z : ℂ => (fun _ : Fin 1 => z ^ 2)) = Set.univ := by
    refine Set.eq_univ_of_forall fun w => ?_
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (w 0) (by norm_num : 0 < 2)
    exact ⟨z, funext fun i => by
      show z ^ 2 = w i
      rw [Subsingleton.elim i 0, hz]⟩
  have hstable : ∀ ℓ ∈ Submodule.span ℤ
      (Set.range (![fun _ => (1 : ℂ), fun _ => Complex.I] : Fin 2 → Fin 1 → ℂ)),
      (fun x => x + ℓ) '' Set.range (fun z : ℂ => (fun _ : Fin 1 => z ^ 2)) =
        Set.range (fun z : ℂ => (fun _ : Fin 1 => z ^ 2)) := by
    intro ℓ _
    rw [hsurj, Set.image_univ]
    exact Set.eq_univ_of_forall fun y => ⟨y - ℓ, sub_add_cancel y ℓ⟩
  obtain ⟨a, b, hab⟩ := h 1 le_rfl (fun z _ => z ^ 2) hdiff
    (![fun _ => (1 : ℂ), fun _ => Complex.I] : Fin 2 → Fin 1 → ℂ) hlin
    ⟨1, Matrix.PosDef.one, hint⟩ hstable
  have h0 : (0 : ℂ) ^ 2 = 0 * a 0 + b 0 := congrFun (hab 0) 0
  have h1 : (1 : ℂ) ^ 2 = 1 * a 0 + b 0 := congrFun (hab 1) 0
  have h2 : (2 : ℂ) ^ 2 = 2 * a 0 + b 0 := congrFun (hab 2) 0
  have h3 : (2 : ℂ) = 0 := by linear_combination h2 - 2 * h1 + h0
  exact two_ne_zero h3
