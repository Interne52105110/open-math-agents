import OMAStatements.S_mo_359009
import Mathlib

/-!
Exactness at the dual says that a functional `φ` on `H` lies in the range of the dual map of `p`
exactly when `φ fiber = 0`. So the dual map is surjective iff every functional vanishes on
`fiber`, that is iff `fiber = 0`. Exactness at `ℝ` says `psi c = 0` iff `c = φ fiber` for some
`φ`; since `psi c = c • psi 1`, this gives `psi 1 ≠ 0` iff all `φ fiber` vanish. Finally, over a
field the dual map of `p` is surjective iff `p` is injective.
-/

theorem OMA.solution : type_of% @OMA.S_mo_359009.main := by
  intro H K X _ _ _ _ _ _ p fiber psi h1 h2
  have hA : fiber = 0 ↔ Function.Surjective p.dualMap := by
    constructor
    · intro hf φ
      exact (h1 φ).mp (by simp [hf])
    · intro hs
      refine (Module.forall_dual_apply_eq_zero_iff ℝ fiber).mp fun φ => ?_
      exact (h1 φ).mpr (hs φ)
  have hB : Function.Surjective p.dualMap ↔ psi 1 ≠ 0 := by
    constructor
    · intro hs hpsi1
      have hf := hA.mpr hs
      obtain ⟨φ, hφ⟩ := (h2 1).mp hpsi1
      simp [hf] at hφ
    · intro hne
      refine hA.mp ((Module.forall_dual_apply_eq_zero_iff ℝ fiber).mp fun φ => ?_)
      have h3 : psi (φ fiber) = 0 := (h2 _).mpr ⟨φ, rfl⟩
      have h4 := map_smul psi (φ fiber) (1 : ℝ)
      rw [smul_eq_mul, mul_one, h3] at h4
      exact (smul_eq_zero.mp h4.symm).resolve_right hne
  exact ⟨hA, hB, hA.trans LinearMap.dualMap_surjective_iff⟩
