import OMAStatements.S_mo_466907
import Mathlib

/-!
Interchanging the two deleted vertices pairs terms with opposite signs.
Appending a greatest element contracts the complex and commutes with translation
when the greatest element is the entire group.
-/

open OMA.S_mo_466907 in
theorem OMA.solution : type_of% @OMA.S_mo_466907.main := by
  let append {P : Type} [Preorder P] (t : P) (ht : ∀ p, p ≤ t) {n : ℕ}
      (σ : Simplex P n) : Simplex P (n+1) := by
    refine ⟨Fin.snoc σ.val t, ?_⟩
    intro i j
    induction j using Fin.lastCases with
    | last => intro _; rw [Fin.snoc_last]; apply ht
    | cast j =>
      induction i using Fin.lastCases with
      | last => intro h; exact (not_le.mpr (Fin.castSucc_lt_last j) h).elim
      | cast i =>
        intro h
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact σ.property (Fin.castSucc_le_castSucc_iff.mp h)
  have app {P : Type} [Preorder P] (t : P) (ht : ∀ p, p ≤ t) {n : ℕ}
      (σ : Simplex P n) : (append t ht σ).val = Fin.snoc σ.val t := rfl
  have drop {P : Type} [Preorder P] (t : P) (ht : ∀ p, p ≤ t) {n : ℕ}
      (σ : Simplex P n) : face (Fin.last _) (append t ht σ) = σ := by
    apply Subtype.ext
    funext i
    simp [face, app]
  have contract {P : Type} [Preorder P] {M : Type} [AddCommGroup M]
      (t : P) (ht : ∀ p, p ≤ t) (n : ℕ) (f : Simplex P (n+1) → M)
      (hf : ∀ σ, coboundary (n+1) f σ = 0) (σ : Simplex P (n+1)) :
      coboundary n (fun τ => (-1 : ℤ)^(n+1) • f (append t ht τ)) σ = f σ := by
    have comm (i : Fin (n+2)) :
        face i.castSucc (append t ht σ) = append t ht (face i σ) := by
      apply Subtype.ext
      funext j
      induction j using Fin.lastCases with
      | last =>
        simp only [face, Function.comp_apply, app, Fin.succAbove_castSucc_of_le _ _ (Fin.le_last _),
          Fin.succ_last, Fin.snoc_last]
      | cast j =>
        simp only [face, Function.comp_apply, app, Fin.castSucc_succAbove_castSucc, Fin.snoc_castSucc]
    have h := hf (append t ht σ)
    rw [coboundary, Fin.sum_univ_castSucc, drop t ht σ] at h
    simp only [comm, Fin.val_castSucc, Fin.val_last] at h
    have eq := eq_neg_of_add_eq_zero_left h
    unfold coboundary
    simp_rw [smul_comm ((-1 : ℤ) ^ _) ((-1 : ℤ) ^ (n+1))]
    rw [← Finset.smul_sum, eq, pow_succ (-1 : ℤ) (n+1), mul_neg_one, neg_smul, neg_neg,
      smul_smul, ← mul_pow]
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P _ M _ n
    constructor
    · intro i j σ hij
      apply Subtype.ext
      funext k
      have h := Fin.succAbove_succAbove_succAbove_predAbove i.castSucc j k
      rw [Fin.succAbove_castSucc_of_le _ _ hij, Fin.predAbove_castSucc_of_le _ _ hij] at h
      exact congrArg σ.val h.symm
    · intro f σ
      unfold coboundary
      simp only [Finset.smul_sum, smul_smul, ← pow_add]
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_involution
        (fun ij _ => (ij.1.succAbove ij.2, ij.2.predAbove ij.1)) ?_ ?_
        (fun _ _ => Finset.mem_univ _) ?_
      · rintro ⟨i,j⟩ _
        have eq : face (j.predAbove i) (face (i.succAbove j) σ) = face j (face i σ) := by
          apply Subtype.ext
          funext k
          exact congrArg σ.val (Fin.succAbove_succAbove_succAbove_predAbove i j k)
        dsimp only
        rw [eq]
        have h : (i.succAbove j).val + (j.predAbove i).val = i.val + j.val + 1 ∨
            i.val + j.val = (i.succAbove j).val + (j.predAbove i).val + 1 := by
          by_cases hij : i ≤ j.castSucc
          · left
            rw [Fin.succAbove_of_le_castSucc _ _ hij, Fin.predAbove_of_le_castSucc _ _ hij,
              Fin.coe_castPred, Fin.val_succ]
            omega
          · right
            have hji := lt_of_not_ge hij
            rw [Fin.succAbove_of_castSucc_lt _ _ hji, Fin.predAbove_of_castSucc_lt _ _ hji,
              Fin.val_castSucc, Fin.val_pred]
            omega
        rcases h with h | h <;> rw [h, pow_succ] <;> simp
      · rintro ⟨i,j⟩ _ _ h
        exact Fin.succAbove_ne i j (congrArg Prod.fst h)
      · rintro ⟨i,j⟩ _
        apply Prod.ext
        · exact Fin.succAbove_succAbove_predAbove i j
        · apply i.succAbove_right_injective
          change i.succAbove ((j.predAbove i).predAbove (i.succAbove j)) =
            i.succAbove j
          have h := Fin.succAbove_succAbove_predAbove (i.succAbove j) (j.predAbove i)
          rw [Fin.succAbove_succAbove_predAbove i j] at h
          exact h
  · intro G _ ℱ M _ n f hf g σ
    unfold coboundary
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (((-1 : ℤ)^i.val) • ·) (hf g (face i σ))
  · intro P _ M _ t ht
    refine ⟨fun n f hf => ⟨_, contract t ht n f hf⟩, ?_⟩
    intro f hf σ
    have h := hf (append t ht σ)
    rw [coboundary, Fin.sum_univ_castSucc, drop t ht σ, Fin.sum_univ_one] at h
    have e : face (0 : Fin 1).castSucc (append t ht σ) =
        (⟨fun _ => t, fun _ _ _ => le_refl t⟩ : Simplex P 0) := by
      apply Subtype.ext
      funext i
      fin_cases i
      change (append t ht σ).val (Fin.last 1) = t
      rw [app t ht σ, Fin.snoc_last]
    rw [e] at h
    simp only [Fin.val_castSucc, Fin.val_zero, pow_zero, one_smul, Fin.val_last, pow_one, neg_smul] at h
    exact (eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact h)).symm
  · rintro G _ ℱ M _ ⟨H,hH,hu⟩ n f hi hf
    let t : { S : Set G // S ∈ CosetPoset G ℱ } :=
      ⟨Set.univ, 1, H, hH, by simp [hu]⟩
    have ht : ∀ p, p ≤ t := fun _ => Set.subset_univ _
    refine ⟨_, ?_, contract t ht n f hf⟩
    intro g σ
    have eq : append t ht (actSimplex g σ) = actSimplex g (append t ht σ) := by
      apply Subtype.ext
      funext i
      apply Subtype.ext
      induction i using Fin.lastCases with
      | cast i => simp only [app, Fin.snoc_castSucc, actSimplex]
      | last =>
        simp only [app, Fin.snoc_last, actSimplex]
        change (Set.univ : Set G) = leftTranslate g Set.univ
        ext x
        exact ⟨fun _ => ⟨g⁻¹*x,Set.mem_univ _,mul_inv_cancel_left g x⟩, fun _ => Set.mem_univ _⟩
    exact congrArg (((-1 : ℤ)^(n+1)) • ·) ((congrArg f eq).trans (hi g _))
