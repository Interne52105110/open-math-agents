import OMAStatements.S_mo_369971
import Mathlib

/-!
The extreme exponents of two nonzero factors add without cancellation.
For inverse factors this forces singleton support. Augmentation then
recovers the coefficient, leaving an additive map on the exponent lattice.
-/

open OMA.S_mo_369971 AddMonoidAlgebra in
theorem OMA.solution : type_of% @OMA.S_mo_369971.main := by
  classical
  intro k _ _ n
  have ha (M : Type) [AddMonoid M] (x : M) (b : k) :
      aug k M (single x b) = b := by simp [aug]
  have hu (f : AddMonoidAlgebra k ℤ) :
      IsUnit f ↔ ∃ (c : kˣ) (m : ℤ), f = single m (c : k) := by
    constructor
    · intro hf
      obtain ⟨g, hg⟩ := hf.exists_right_inv
      have hF : f.coeff.support.Nonempty :=
        Finsupp.support_nonempty_iff.mpr (mt coeff_eq_zero.mp hf.ne_zero)
      have hG : g.coeff.support.Nonempty := by
        apply Finsupp.support_nonempty_iff.mpr
        intro h
        simp [coeff_eq_zero.mp h] at hg
      have extreme (a b : ℤ) (h : a ∈ f.coeff.support) (j : b ∈ g.coeff.support)
          (u : UniqueAdd f.coeff.support g.coeff.support a b) : a + b = 0 := by
        have hne : (f * g).coeff (a + b) ≠ 0 := by
          rw [coeff_mul_add_of_uniqueAdd u]
          exact mul_ne_zero (Finsupp.mem_support_iff.mp h) (Finsupp.mem_support_iff.mp j)
        by_contra hn
        rw [hg, one_def, coeff_single, Finsupp.single_eq_of_ne hn] at hne
        exact hne rfl
      obtain ⟨a, a₁, a₂⟩ := Finset.exists_min_image _ id hF
      obtain ⟨b, b₁, b₂⟩ := Finset.exists_min_image _ id hG
      obtain ⟨c, c₁, c₂⟩ := Finset.exists_max_image _ id hF
      obtain ⟨d, d₁, d₂⟩ := Finset.exists_max_image _ id hG
      simp only [id_eq] at a₂ b₂ c₂ d₂
      have low := extreme a b a₁ b₁ (by
        intro i j hi hj he
        have := a₂ i hi
        have := b₂ j hj
        omega)
      have high := extreme c d c₁ d₁ (by
        intro i j hi hj he
        have := c₂ i hi
        have := d₂ j hj
        omega)
      have hs : f = single a (f.coeff a) := by
        ext i
        by_cases hi : i = a
        · subst i
          rw [coeff_single, Finsupp.single_eq_same]
        rw [coeff_single, Finsupp.single_eq_of_ne hi]
        by_contra h
        have hm := Finsupp.mem_support_iff.mpr h
        have := a₂ i hm
        have := c₂ i hm
        have := b₂ d d₁
        omega
      have hc := hf.map (aug k ℤ)
      rw [hs, ha] at hc
      exact ⟨hc.unit, a, hs⟩
    · rintro ⟨c, m, rfl⟩
      refine isUnit_iff_exists_inv.mpr ⟨single (-m) (↑c⁻¹ : k), ?_⟩
      rw [single_mul_single, add_neg_cancel, Units.mul_inv, one_def]
  refine ⟨hu, ?_⟩
  let P := {φ : AddMonoidAlgebra k (Fin n → ℤ) →ₐ[k] AddMonoidAlgebra k ℤ //
    (aug k ℤ).comp φ = aug k (Fin n → ℤ)}
  let F : (Fin n → ℤ) → P := fun a =>
    ⟨lift k (AddMonoidAlgebra k ℤ) (Fin n → ℤ) {
      toFun := fun x => single (∑ i, x.toAdd i * a i) 1
      map_one' := by
        change single (∑ i, (0 : Fin n → ℤ) i * a i) (1 : k) = 1
        rw [one_def]
        simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      map_mul' := by
        intro x y
        rw [show (x * y).toAdd = x.toAdd + y.toAdd from rfl]
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib,
          single_mul_single, one_mul] }, by
        apply (lift k _ _).symm.injective
        apply MonoidHom.ext
        intro x
        rw [lift_symm_apply, lift_symm_apply, AlgHom.comp_apply, lift_single, one_smul]
        exact (ha ℤ (∑ i, x.toAdd i * a i) 1).trans (ha _ x.toAdd 1).symm⟩
  have hF (a x : Fin n → ℤ) :
      (F a).val (single x 1) = single (∑ i, x i * a i) 1 := by
    simp [F]
  have hgen (a : Fin n → ℤ) (i : Fin n) :
      (F a).val (single (Pi.single i (1 : ℤ)) 1) = single (a i) 1 := by
    rw [hF, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  have hinj : Function.Injective F := by
    intro a b h
    funext i
    apply (single_left_inj (one_ne_zero : (1 : k) ≠ 0)).mp
    rw [← hgen, ← hgen, h]
  have hsurj : Function.Surjective F := by
    intro p
    have hex (x : Fin n → ℤ) : ∃ m : ℤ, p.val (single x 1) = single m 1 := by
      have ht : IsUnit (single x (1 : k)) := by
        refine isUnit_iff_exists_inv.mpr ⟨single (-x) 1, ?_⟩
        rw [single_mul_single, add_neg_cancel, one_mul, one_def]
      obtain ⟨c, m, hm⟩ := (hu _).mp (ht.map p.val)
      have hh := DFunLike.congr_fun p.property (single x 1)
      rw [AlgHom.comp_apply, hm, ha, ha] at hh
      exact ⟨m, hm.trans (congrArg (single m) hh)⟩
    choose t ht using hex
    let T : (Fin n → ℤ) →+ ℤ := {
      toFun := t
      map_zero' := by
        apply (single_left_inj (one_ne_zero : (1 : k) ≠ 0)).mp
        rw [← ht, ← one_def, map_one, one_def]
      map_add' := by
        intro x y
        apply (single_left_inj (one_ne_zero : (1 : k) ≠ 0)).mp
        have h := map_mul p.val (single x 1) (single y 1)
        simpa only [single_mul_single, one_mul, ht] using h }
    refine ⟨fun i => T (Pi.single i 1), Subtype.ext ?_⟩
    apply (lift k _ _).symm.injective
    apply MonoidHom.ext
    intro x
    rw [lift_symm_apply, lift_symm_apply, hF, ht]
    have hsum : ∑ i, x.toAdd i • (Pi.single i 1 : Fin n → ℤ) = x.toAdd := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        simp [Pi.single_eq_of_ne (Ne.symm hi)]
      · simp
    have he := congrArg T hsum
    rw [map_sum] at he
    simp only [map_zsmul] at he
    simp only [zsmul_eq_mul] at he
    exact congrArg (fun z => single z (1 : k)) he
  exact ⟨Equiv.ofBijective F ⟨hinj, hsurj⟩, hgen⟩
