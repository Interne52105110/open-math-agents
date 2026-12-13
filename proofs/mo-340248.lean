import OMAStatements.S_mo_340248
import Mathlib

/-!
Divide the Cartier divisor supplied by relative triviality by the index.
Its local equation at each prime supplies an integer order.
-/

open OMA.S_mo_340248 in
theorem OMA.solution : type_of% @OMA.S_mo_340248.main := by
  intro k _ _ _ X Z f hf _ _ _ _ _ _ KX Δ KZ B _ _ _ _ I hI ht
  obtain ⟨G, P, hp, hr⟩ := ht
  let L : Divisor Z.scheme := (I : ℚ)⁻¹ • G
  have he : I • L = G := by
    unfold L
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      mul_inv_cancel₀ (by exact_mod_cast hI.ne'), one_smul]
  refine ⟨L - (KZ + B), ?_⟩
  rw [add_sub_cancel, he]
  constructor
  · exact ⟨I, P, hI, by rw [he]; exact hp, hr⟩
  · intro e
    obtain ⟨r, _, h⟩ := hp.1 e.val
    obtain ⟨m, _, _, hm, _, _⟩ := h e (specializes_refl _)
    exact ⟨m, hm⟩
