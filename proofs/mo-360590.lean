import OMAStatements.S_mo_360590
import Mathlib

/-!
Give a product of two finite fields the grading concentrated in degree zero. The first factor ideal is a projective direct summand with zero conormal module, but every regular sequence in an Artinian ring is empty.
-/

open CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360590.main) := by
  intro H
  let R := ZMod 2 × ZMod 2
  let A : ℕ → AddSubmonoid R := fun i => if i = 0 then ⊤ else ⊥
  have all0 (x : R) : x ∈ A 0 := by simp [A]
  let d : R →+ ↥(A 0) := ⟨⟨fun x => ⟨x,all0 x⟩, rfl⟩,fun _ _ => rfl⟩
  let D := (DirectSum.of (fun i => ↥(A i)) 0).comp d
  let _ : DirectSum.Decomposition A := by
    apply DirectSum.Decomposition.ofAddHom A D
    · apply AddMonoidHom.ext
      intro x
      exact DirectSum.coeAddMonoidHom_of A 0 (d x)
    apply DirectSum.addHom_ext
    intro i y
    rw [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of, AddMonoidHom.id_apply]
    by_cases h : i = 0
    · subst i
      rfl
    have hy : y = 0 := Subtype.ext (by simpa [A,h] using y.property)
    rw [hy, ZeroMemClass.coe_zero, map_zero, map_zero]
  let _ : GradedRing A :=
    { one_mem := all0 _
      mul_mem := by
        intro i j x y hx hy
        by_cases hi : i = 0
        · subst i
          by_cases hj : j = 0
          · subst j
            exact all0 _
          have e : y = 0 := by simpa [A,hj] using hy
          rw [e,mul_zero]
          exact zero_mem _
        have e : x = 0 := by simpa [A,hi] using hx
        rw [e,zero_mul]
        exact zero_mem _ }
  let I : Ideal R := RingHom.ker (RingHom.snd (ZMod 2) (ZMod 2))
  have mem (x : R) : x ∈ I ↔ x.2 = 0 := Iff.rfl
  have hn : I ≠ ⊤ := by
    intro e
    have h : (1 : R) ∈ I := e.symm ▸ Submodule.mem_top
    exact one_ne_zero ((mem _).mp h)
  have hh : I.IsHomogeneous A := by
    intro i x hx
    by_cases hi : 0 = i
    · subst i
      rw [DirectSum.decompose_of_mem_same A (all0 x)]
      exact hx
    rw [DirectSum.decompose_of_mem_ne A (all0 x) hi]
    exact I.zero_mem
  let u : R := (1,0)
  have hu : u ∈ I := by exact (mem _).mpr rfl
  have ux (x : I) : x.val * u = x.val := by
    apply Prod.ext
    · exact mul_one _
    exact (mul_zero _).trans ((mem _).mp x.property).symm
  let s : R →ₗ[R] I := (LinearMap.id (R := R) (M := R)).smulRight (⟨u,hu⟩ : I)
  have pr : Module.Projective R I :=
    Module.Projective.of_split I.subtype s (LinearMap.ext fun x => Subtype.ext (ux x))
  have pd : HasProjectiveDimensionLE (ModuleCat.of R I) 0 :=
    projective_iff_hasProjectiveDimensionLT_one.mp
      ((IsProjective.iff_projective _).mp pr)
  have sub : Subsingleton I.Cotangent := by
    apply I.cotangent_subsingleton_iff.mpr
    change I * I = I
    refine le_antisymm Ideal.mul_le_left ?_
    intro x hx
    rw [← show x * u = x from ux ⟨x,hx⟩]
    exact Ideal.mul_mem_mul hx hu
  obtain ⟨rs,he,hr,_⟩ := H R (AddSubmonoid R) A I hn hh ⟨0,pd⟩
    ⟨Empty, Module.Basis.empty _, fun j => nomatch j⟩
  have er := RingTheory.Sequence.eq_nil_of_isRegular_on_artinian hr
  rw [er, Ideal.ofList_nil] at he
  rw [← he] at hu
  have hz : u = 0 := hu
  exact one_ne_zero (show (1 : ZMod 2) = 0 from congrArg Prod.fst hz)
