import OMAStatements.S_mo_272240
import Mathlib

/-!
If `M` were closed, `ν'` would be supported on `M`. Equivariance and invariance of `ν'` make
`rep ν'` constant, equal to `rep ν' 1 = 1`, hence `rep ν' = rep ν`. Injectivity gives `ν = ν'`,
contradicting that `ν` is not invariant while `ν'` is.
-/

theorem OMA.solution : type_of% @OMA.S_mo_272240.main := by
  intro Γ X _ _ _ _ M rep ν ν' _ _ hnorm hequiv hinj hνM hνrep hνnoninv hν'M hν'inv hclosed
  rw [hclosed.closure_eq] at hν'M
  have hrep' : rep ν' = fun _ => 1 := by
    funext γ
    have h := hequiv γ ν' γ
    rw [hν'inv γ, inv_mul_cancel] at h
    rw [h, hnorm ν' inferInstance]
  have heq : ν = ν' := hinj ν ν' inferInstance inferInstance hνM hν'M (hνrep.trans hrep'.symm)
  obtain ⟨g, hg⟩ := hνnoninv
  rw [heq] at hg
  exact hg (hν'inv g)
