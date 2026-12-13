import OMAStatements.S_mo_322474
import Mathlib

/-!
The third cross-effect measures the failure of additivity in the first slot.
Use symmetry for the second slot and Pascal’s identity for scaling.
-/

open OMA.S_mo_322474 in
theorem OMA.solution : type_of% @OMA.S_mo_322474.main := by
  intro M N _ _ T hT
  have sym (x y : M) : cr2 T x y = cr2 T y x := by
    unfold cr2
    rw [add_comm x y]
    abel
  have e (x y z : M) : cr3 T x y z = cr2 T (x + y) z - (cr2 T x z + cr2 T y z) := by
    unfold cr2 cr3
    abel
  have ha (h : ∀ x y z, cr3 T x y z = 0) (x y z : M) :
      cr2 T (x + y) z = cr2 T x z + cr2 T y z :=
    sub_eq_zero.mp ((e x y z).symm.trans (h x y z))
  refine ⟨⟨?_, ?_⟩, ⟨sym, ?_, ?_⟩, ?_⟩
  · intro h x y z
    rw [e, h.1, sub_self]
  · intro h
    refine ⟨ha h, fun x y z => ?_⟩
    rw [sym x, ha h, sym y x, sym z x]
  · simp [cr2, hT]
  · simp [cr2, hT]
  · intro h n x
    have hm (m : ℕ) : cr2 T (m • x) x = m • cr2 T x x := by
      induction m with
      | zero => simp [cr2, hT]
      | succ m ih => rw [succ_nsmul, ha h, ih, succ_nsmul]
    induction n with
    | zero => simp [hT]
    | succ n ih =>
      have hn := hm n
      change T (n • x + x) - T (n • x) - T x = n • cr2 T x x at hn
      rw [succ_nsmul, Nat.choose_succ_succ, Nat.choose_one_right, succ_nsmul]
      simp only [add_smul]
      rw [ih] at hn
      rw [sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp hn)]
      abel
