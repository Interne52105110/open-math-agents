import OMAStatements.S_mo_262667
import Mathlib

/-!
A nonzero integer coordinate cannot be divisible by all powers of p.
Apply this to a multiple in the kernel, and use modular reduction for the example.
-/

open OMA.S_mo_262667 in
theorem OMA.solution : type_of% @OMA.S_mo_262667.main := by
  have sep (p : ℕ) (hp : 2 ≤ p) (a : ℤ) (ha : a ≠ 0) :
      ∃ n : ℕ, ¬ ((p^n : ℕ) : ℤ) ∣ a := by
    refine ⟨a.natAbs, fun h => ?_⟩
    have le := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (Int.natAbs_dvd_natAbs.mpr h)
    rw [Int.natAbs_natCast] at le
    exact (show a.natAbs < 2 ^ a.natAbs from Nat.lt_two_pow_self).not_ge ((Nat.pow_le_pow_left hp _).trans le)
  refine ⟨?_, ?_, ?_⟩
  · intro A _ p H _ τ κ hp hc hs x hx m hm
    obtain ⟨f,hf⟩ := hc x hx
    obtain ⟨n,hn⟩ := sep p hp (m * f x) (mul_ne_zero hm hf)
    refine ⟨n,fun h => hn ?_⟩
    rw [← map_zsmul] at h
    obtain ⟨b,hb⟩ := (hs.1 n _).mp h
    have eq := congrArg f hb
    rw [map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul] at eq
    exact ⟨f b, eq.symm⟩
  · intro A _ p H G _ _ τ σ κ ψ hp hc hs _ ker x hx m hm
    by_contra! h
    obtain ⟨k,hk,hkill⟩ := ker (fun n => m • κ n x)
      (fun n => by rw [map_zsmul, hs.2]) (fun n => by rw [map_zsmul, h])
    obtain ⟨f,hf⟩ := hc x hx
    obtain ⟨n,hn⟩ := sep p hp ((k*m) * f x) (mul_ne_zero (mul_ne_zero hk hm) hf)
    have z := hkill n
    rw [← mul_smul, ← map_zsmul] at z
    obtain ⟨b,hb⟩ := (hs.1 n _).mp z
    have eq := congrArg f hb
    rw [map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul] at eq
    exact hn ⟨f b, eq.symm⟩
  · intro p hp
    let H := fun n : ℕ => ZMod (p^n)
    let τ : ∀ n, H (n+1) →+ H n := fun n =>
      (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p^n))).toAddMonoidHom
    let κ : ∀ n, ℤ →+ H n := fun n => (Int.castRingHom (ZMod (p^n))).toAddMonoidHom
    refine ⟨ℤ,inferInstance,1,H,H,fun n => inferInstanceAs (AddCommGroup (ZMod (p^n))),
      fun n => inferInstanceAs (AddCommGroup (ZMod (p^n))),τ,τ,κ,fun _ => 0,
      ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro x hx
      exact ⟨AddMonoidHom.id ℤ, fun h => hx 1 one_ne_zero ((one_smul ℤ x).trans h)⟩
    · intro m hm
      simpa [zsmul_eq_mul] using hm
    · intro n a
      change (a : ZMod (p^n)) = 0 ↔ _
      simp only [ZMod.intCast_zmod_eq_zero_iff_dvd, zsmul_eq_mul]
      exact ⟨fun ⟨b,h⟩ => ⟨b,h.symm⟩,fun ⟨b,h⟩ => ⟨b,h.symm⟩⟩
    · intro n a
      exact map_intCast (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p^n))) a
    · intro n x
      exact map_zero (τ n)
    · intro m hm
      obtain ⟨n,hn⟩ := sep p hp m hm
      refine ⟨n,fun h => hn ?_⟩
      rw [← map_zsmul, zsmul_eq_mul, mul_one] at h
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
    · intro n
      rfl
