import OMAStatements.S_mo_497333
import Mathlib

/-!
The coordinate idempotents annihilate the other weight summands.
Thus projection recovers every component of a direct sum element.
The constant unit has infinitely many nonzero coordinates.
-/

open OMA.S_mo_497333 in
theorem OMA.solution : type_of% @OMA.S_mo_497333.main := by
  classical
  have mainPart (M : Type) [AddCommGroup M] [Module ProdInt M] :
      Function.Injective (sumMap M) ∧
      (∀ (x : DirectSum ℤ (fun i => ↥(weightSummand M i))) (n : ℤ),
        projMap M (sumMap M x) n = x n) ∧
      (Function.Bijective (sumMap M) ↔
        ∀ m : M, ∃ s : Finset ℤ, m = ∑ n ∈ s, coordIdem n • m) := by
    have single (i : ℤ) (x : weightSummand M i) :
        sumMap M (DirectSum.of (fun i => ↥(weightSummand M i)) i x) = x.val :=
      DirectSum.toModule_lof ProdInt (φ := fun n : ℤ => (weightSummand M n).subtype) i x
    have recover (x : DirectSum ℤ (fun i => ↥(weightSummand M i))) (n : ℤ) :
        projMap M (sumMap M x) n = x n := by
      induction x using DirectSum.induction_on with
      | zero => rw [map_zero, map_zero]; rfl
      | add x y hx hy =>
        rw [map_add, map_add, Pi.add_apply, hx, hy]
        rfl
      | of i x =>
        rw [single]
        apply Subtype.ext
        by_cases h : n = i
        · subst n
          rw [DirectSum.of_eq_same]
          exact x.property
        · rw [DirectSum.of_eq_of_ne _ _ _ h]
          change coordIdem n • x.val = (0 : M)
          have e : coordIdem n * coordIdem i = 0 := by
            funext k
            by_cases hk : k = n
            · subst k; simp [coordIdem, h]
            · simp [coordIdem, hk]
          calc
            _ = coordIdem n • (coordIdem i • x.val) :=
              congrArg (fun y : M => coordIdem n • y) (show coordIdem i • x.val = x.val from x.property).symm
            _ = 0 := by rw [smul_smul, e, zero_smul]
    have inj : Function.Injective (sumMap M) := by
      intro x y h
      apply DirectSum.ext
      intro n
      rw [← recover x n, ← recover y n, h]
    refine ⟨inj, recover, ?_⟩
    constructor
    · intro h m
      obtain ⟨x, rfl⟩ := h.2 m
      refine ⟨x.support, ?_⟩
      have e := congrArg (sumMap M) (DirectSum.sum_support_of x)
      rw [map_sum] at e
      refine e.symm.trans (Finset.sum_congr rfl ?_)
      intro i _
      rw [single]
      exact congrArg Subtype.val (recover x i).symm
    · intro h
      refine ⟨inj, ?_⟩
      intro m
      obtain ⟨s, hs⟩ := h m
      refine ⟨∑ i ∈ s, DirectSum.of (fun i => ↥(weightSummand M i)) i (projMap M m i), ?_⟩
      rw [map_sum]
      exact (Finset.sum_congr rfl (fun i _ => single i (projMap M m i))).trans hs.symm
  refine ⟨mainPart, ?_⟩
  intro sur
  obtain ⟨s, hs⟩ := (mainPart ProdInt).2.2.mp ⟨(mainPart ProdInt).1, sur⟩ 1
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset s
  have e := congrFun hs k
  rw [Finset.sum_apply, Finset.sum_eq_zero] at e
  · exact one_ne_zero (α := ℤ) e
  · intro i hi
    have h : k ≠ i := fun h => hk (h.symm ▸ hi)
    simp [coordIdem, h]
