import OMAStatements.S_mo_290410
import Mathlib

/-!
Counterexample: `0 → ℤ --(2·)--> ℤ --> ZMod 2 → 0` is exact, `ℤ` is torsion-free,
but `2 • (1 : ZMod 2) = 0` with `1 ≠ 0`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290410.main) := by
  intro h
  refine absurd (h ℤ ℤ (ZMod 2) (AddMonoidHom.mulLeft (2 : ℤ)) (Int.castAddHom (ZMod 2))
    ?_ ?_ ?_ ?_ ?_ 2 two_ne_zero 1 ?_) (by decide)
  · intro x y hxy
    have h2 : 2 * x = 2 * y := hxy
    omega
  · intro c
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective c
    exact ⟨z, hz⟩
  · intro b
    change ((b : ZMod 2) = 0 ↔ ∃ a : ℤ, 2 * a = b)
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, by omega⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, by omega⟩
  · intro n hn x hx
    exact (smul_eq_zero.mp hx).resolve_left hn
  · intro n hn x hx
    exact (smul_eq_zero.mp hx).resolve_left hn
  · decide
