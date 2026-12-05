import OMAStatements.S_mo_359442
import Mathlib

/-!
If a P + b Q = 0, applying f and g gives a linear system over ZMod p with nonzero determinant,
so p divides a and b. Dividing by p (injectivity of multiplication by p) gives a relation with
a / p and b / p, so by induction every power of p divides a and b, hence a = b = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_359442.main := by
  intro F _ _ W V _ _ P Q p hp f g _ _ hinj hdet
  have hstep : ∀ a b : ℤ, a • P + b • Q = 0 → (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
    intro a b hab
    have h1 : (a : ZMod p) * f P + (b : ZMod p) * f Q = 0 := by
      have h := congrArg f hab
      rw [map_add, map_zsmul, map_zsmul, map_zero, zsmul_eq_mul, zsmul_eq_mul] at h
      exact h
    have h2 : (a : ZMod p) * g P + (b : ZMod p) * g Q = 0 := by
      have h := congrArg g hab
      rw [map_add, map_zsmul, map_zsmul, map_zero, zsmul_eq_mul, zsmul_eq_mul] at h
      exact h
    have ha : (a : ZMod p) * (f P * g Q - f Q * g P) = 0 := by
      linear_combination g Q * h1 - f Q * h2
    have hb : (b : ZMod p) * (f P * g Q - f Q * g P) = 0 := by
      linear_combination f P * h2 - g P * h1
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ((mul_eq_zero.mp ha).resolve_right hdet),
      (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp ((mul_eq_zero.mp hb).resolve_right hdet)⟩
  have key : ∀ k : ℕ, ∀ a b : ℤ, a • P + b • Q = 0 → (p : ℤ) ^ k ∣ a ∧ (p : ℤ) ^ k ∣ b := by
    intro k
    induction k with
    | zero =>
      intro a b _
      simp
    | succ k ih =>
      intro a b hab
      obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := hstep a b hab
      have hrel : a' • P + b' • Q = 0 := by
        apply hinj
        exact (smul_add (p : ℤ) (a' • P) (b' • Q)).trans
          ((congrArg₂ (· + ·) (smul_smul (p : ℤ) a' P) (smul_smul (p : ℤ) b' Q)).trans
            (hab.trans (zsmul_zero (p : ℤ)).symm))
      obtain ⟨h1, h2⟩ := ih a' b' hrel
      rw [pow_succ']
      exact ⟨mul_dvd_mul_left _ h1, mul_dvd_mul_left _ h2⟩
  have hfin : ∀ c : ℤ, (∀ k : ℕ, (p : ℤ) ^ k ∣ c) → c = 0 := by
    intro c hc
    by_contra hne
    have h1 := Int.natAbs_dvd_natAbs.mpr (hc c.natAbs)
    rw [Int.natAbs_pow, Int.natAbs_natCast] at h1
    have h2 := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) h1
    have h3 : c.natAbs < p ^ c.natAbs := Nat.lt_pow_self hp.out.one_lt
    omega
  intro a b hab
  exact ⟨hfin a (fun k => (key k a b hab).1), hfin b (fun k => (key k a b hab).2)⟩
