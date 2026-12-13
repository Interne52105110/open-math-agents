import OMAStatements.S_mo_137906
import Mathlib

/-!
The tail is an intersection of closed coordinate kernels. Unit vectors at k
and zero distinguish it from both extremes. The shift moves every imposed
zero one position to the right and supplies a new zero at the start.
-/

open OMA.S_mo_137906 in
theorem OMA.solution : type_of% @OMA.S_mo_137906.main := by
  intro T w h₀ hs k hk
  have mem (x : H) : x ∈ tail k ↔ ∀ i : Fin k, x i.val = 0 := by
    unfold tail
    rw [Submodule.mem_iInf]
    rfl
  let e : ℕ → H := fun j => lp.single (E := fun _ : ℕ => ℂ) 2 j 1
  have self (j : ℕ) : e j j = 1 := lp.single_apply_self _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · have eq : (tail k : Set H) = ⋂ i : Fin k, {x : H | x i.val = 0} := by
      ext x
      rw [Set.mem_iInter]
      exact mem x
    rw [eq]
    apply isClosed_iInter
    intro i
    exact isClosed_eq (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 i.val).continuous continuous_const
  · intro h
    have he : e k ∈ tail k := (mem _).mpr fun i =>
      lp.single_apply_ne _ _ _ i.isLt.ne
    rw [h, Submodule.mem_bot] at he
    have hz := self k
    rw [he] at hz
    exact zero_ne_one (α := ℂ) hz
  · intro h
    have he : e 0 ∈ tail k := by rw [h]; exact Submodule.mem_top
    have hz : e 0 0 = 0 := (mem _).mp he ⟨0, hk⟩
    exact one_ne_zero ((self 0).symm.trans hz)
  · intro x hx
    apply (mem _).mpr
    rintro ⟨n, hn⟩
    change T x n = 0
    cases n with
    | zero => exact h₀ x
    | succ n =>
      have hz : x n = 0 := (mem _).mp hx ⟨n, by omega⟩
      rw [hs, hz, mul_zero]
