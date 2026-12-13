import OMAStatements.S_mo_306250
import Mathlib

/-!
Translate the summation index on the left to preserve convolution.
Inversion fixes invariant functions and reverses the order of convolution.
-/

open OMA.S_mo_306250 in
theorem OMA.solution : type_of% @OMA.S_mo_306250.main := by
  intro G _ _ K R _
  have inv (f : G → R) (hf : IsBiInvariant K f) (x : G) (a b : K) :
      f (a.val * x * b.val) = f x := hf a b x
  have cl (f h : G → R) (hf : IsBiInvariant K f) (hh : IsBiInvariant K h) :
      IsBiInvariant K (conv f h) := by
    intro a b x
    unfold conv
    symm
    apply Fintype.sum_equiv (Equiv.mulLeft a.val)
    intro y
    change f y * h (y⁻¹ * x) = f (a.val * y) * h ((a.val * y)⁻¹ * (a.val * x * b.val))
    have hf' : f (a.val * y) = f y := by simpa using hf a 1 y
    have hh' : h (y⁻¹ * x * b.val) = h (y⁻¹ * x) := by simpa using hh 1 b (y⁻¹ * x)
    rw [hf', show (a.val * y)⁻¹ * (a.val * x * b.val) = y⁻¹ * x * b.val by group, hh']
  constructor
  · intro f h hf hh
    exact ⟨fun a b x => congrArg₂ (· + ·) (hf a b x) (hh a b x),
      fun r a b x => congrArg (r * ·) (hf a b x), cl f h hf hh⟩
  · intro hd f h hf hh
    have sym (p : G → R) (hp : IsBiInvariant K p) (x : G) : p x⁻¹ = p x := by
      obtain ⟨a, b, e⟩ := hd x
      rw [e, inv p hp x a b]
    funext x
    rw [← sym (conv f h) (cl f h hf hh) x]
    unfold conv
    apply Fintype.sum_equiv (Equiv.mulLeft x)
    intro y
    change f y * h (y⁻¹ * x⁻¹) = h (x * y) * f ((x * y)⁻¹ * x)
    rw [← mul_inv_rev, sym h hh, show (x * y)⁻¹ * x = y⁻¹ by group, sym f hf, mul_comm]
