import OMAStatements.S_mo_348436
import Mathlib

/-!
Cantor space is compact and infinite. Preservation would lift the coordinate projections to a continuous injection into the discrete product, whose compact image must be finite.
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_348436.main := by
  have hi : Infinite (ℕ → Bool) := by
    apply Infinite.of_injective (fun n : ℕ => fun k : ℕ => decide (n = k))
    intro i j h
    simpa using (congrFun h j)
  constructor
  · intro hd
    exact (Set.infinite_univ (α := ℕ → Bool)) isCompact_univ.finite_of_discrete
  · intro hp
    let P := TopCat.of (ℕ → Bool)
    let p (n : ℕ) : P ⟶ TopCat.discrete.obj Bool :=
      TopCat.ofHom (X := ℕ → Bool) (Y := Bool) ⟨fun x => x n, continuous_apply n⟩
    let c : Cone (Discrete.functor (fun _ : ℕ => Bool) ⋙ TopCat.discrete) :=
      { pt := P
        π := Discrete.natTrans (fun i => p i.as) }
    let h := isLimitOfPreserves TopCat.discrete
      (Types.productLimitCone.{0, 0} (fun _ : ℕ => Bool)).isLimit
    let f : P ⟶ TopCat.discrete.obj (ℕ → Bool) := h.lift c
    have hf (x : ℕ → Bool) (n : ℕ) : f x n = x n :=
      ConcreteCategory.congr_hom (h.fac c ⟨n⟩) x
    have inj : Function.Injective f := by
      intro x y he
      funext i
      exact (hf x i).symm.trans ((congrFun he i).trans (hf y i))
    have hc : Continuous (f : (ℕ → Bool) → TopCat.discrete.obj (ℕ → Bool)) :=
      f.hom.continuous
    exact (Set.infinite_range_of_injective inj) (isCompact_range hc).finite_of_discrete
