import OMAStatements.S_mo_20193
import Mathlib

/-!
Telescope lifted words, then test closedness against each coordinate
of the chosen paths. On the double cover only the two coefficients
over the switching edge are constrained, and caps remove both.
-/

open OMA.S_mo_20193 in
theorem OMA.solution : type_of% @OMA.S_mo_20193.main := by
  have hb (E S : Type) [Fintype E] [Fintype S] [DecidableEq E] [DecidableEq S]
      (p : E → Equiv.Perm S) (u : Word E) (s : S) (w : S → ℤ) :
      boundary p (lifted p u s) w = w s - w (dest p u s) := by
    unfold boundary
    induction u generalizing s with
    | nil => simp [lifted, dest]
    | cons a u ih =>
      rcases a with ⟨e, b⟩
      have he (x : S) : (p e) x = s ↔ x = (p e).symm s := by
        exact ⟨fun h => (p e).injective (h.trans ((p e).apply_symm_apply s).symm),
          fun h => (congrArg (p e) h).trans ((p e).apply_symm_apply s)⟩
      cases b <;>
        simp [lifted, dest, add_mul, Finset.sum_add_distrib, ite_mul, he,
          ih, step]
  have hh (v) : closed mono (handles v) := by
    intro w
    simp [boundary, Fintype.sum_option, handles, mono]
  refine ⟨?_, hb, ?_, ?_, hh, ?_, ?_⟩
  · intro E S _ _ _ _ p o r hr
    constructor
    · intro e s w
      have ht (x : S) := hb E S p (r x) o w
      unfold boundary at ht ⊢
      simp [loop, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ite_mul, ht, hr]
    · intro z hz i j
      have ht := hz (fun k => lifted p (r k) o i j)
      unfold boundary at ht
      simp [loop, mul_add, Finset.sum_add_distrib, mul_ite, ht]
  · intro u i j
    induction u with
    | nil => simp [lifted, downstairs]
    | cons a u ih =>
      rcases a with ⟨(_ | e), (_ | _)⟩ <;> cases j <;>
        simp [lifted, downstairs, step, mono] at * <;> linarith
  · intro σ
    have hn := σ.injective.ne (show false ≠ true by decide)
    cases h₀ : σ false <;> cases h₁ : σ true <;>
      simp [Bool.forall_bool, mono, h₀, h₁] at *
  · intro z hz
    have he := hz (fun b => if b then 1 else 0)
    simp [boundary, Fintype.sum_option, mono] at he
    refine ⟨fun i j => z (some i) j, ⟨z none false, 0, ?_⟩, ?_⟩
    · rintro (_ | i) j <;> cases j <;> simp [handles, cap]
      omega
    · rintro v ⟨a, b, h⟩
      funext i j
      simpa [handles, cap] using (h (some i) j).symm
  · let v := fun (_ : Bool) (j : Bool) => if j then (1 : ℤ) else 0
    refine ⟨handles v, hh v, ?_⟩
    rintro ⟨a, b, h⟩
    have he := h (some false) false
    simp [handles, v, cap] at he
