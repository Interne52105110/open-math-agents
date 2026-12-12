import OMAStatements.S_mo_98068
import Mathlib

/-!
(1) If `x` is nilpotent, write `1 = a * x + z` with `z` in a complement `J` of `(x)`; then
`x * z ∈ (x) ⊓ J = ⊥`, so `x = a * x ^ 2`, hence `x = a ^ n * x ^ (n + 1) = 0`.
(2) A finite-dimensional algebra is Artinian, and a reduced Artinian ring is semisimple
(Mathlib), so its ideal lattice is complemented.
-/

theorem OMA.solution : type_of% @OMA.S_mo_98068.main := by
  have part1 : ∀ (R : Type) [CommRing R], OMA.S_mo_98068.IsSemisimpleRing R → IsReduced R := by
    intro R _ hR
    refine ⟨fun x hx => ?_⟩
    obtain ⟨n, hn⟩ := hx
    obtain ⟨J, hJ1, hJ2⟩ := hR (Ideal.span {x})
    have h1 : (1 : R) ∈ Ideal.span {x} ⊔ J := by rw [hJ2]; exact Submodule.mem_top
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp h1
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    have hxI : x ∈ Ideal.span {x} := Ideal.mem_span_singleton_self x
    have hxz : x * z ∈ Ideal.span {x} ⊓ J :=
      ⟨(Ideal.span {x}).mul_mem_right z hxI, J.mul_mem_left x hz⟩
    rw [hJ1] at hxz
    have hxz0 : x * z = 0 := hxz
    have hx2 : x = a * x ^ 2 := by linear_combination -x * hyz + hxz0
    have hk : ∀ k : ℕ, x = a ^ k * x ^ (k + 1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => linear_combination ih + a ^ k * x ^ k * hx2
    rw [hk n, pow_succ, hn]
    simp
  refine ⟨part1, ?_⟩
  intro k R _ _ _ _
  refine ⟨part1 R, fun hred => ?_⟩
  have : IsArtinianRing R := IsArtinianRing.of_finite k R
  have : _root_.IsSemisimpleRing R := IsArtinianRing.isSemisimpleRing_of_isReduced R
  intro I
  obtain ⟨J, hJ⟩ := exists_isCompl I
  exact ⟨J, hJ.inf_eq_bot, hJ.sup_eq_top⟩
