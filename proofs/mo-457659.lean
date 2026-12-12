import OMAStatements.S_mo_457659
import Mathlib

/-!
Clear denominators for the embeddings. Every source element is divisible by
arbitrary powers of the other prime, which must then divide the image numerator.
-/

open OMA.S_mo_457659 in
theorem OMA.solution : type_of% @OMA.S_mo_457659.main := by
  intro p q hp hq hpq
  have clearDen (r : ℚ) : (r.den : ℚ) * r = r.num := by
    rw [mul_comm]
    exact ((div_eq_iff (by exact_mod_cast r.den_ne_zero : (r.den : ℚ) ≠ 0)).mp r.num_div_den).symm
  have emb (a : ℕ) (ha : a.Prime) :
      Function.Injective (locAtPrime a ha).subtype ∧
      ∀ r : ℚ, ∃ m : ℕ, 0 < m ∧ ∃ x : locAtPrime a ha, (x : ℚ) = (m : ℚ) * r := by
    refine ⟨fun _ _ h => Subtype.ext h, fun r => ⟨r.den,r.den_pos,⟨r.num,?_⟩,(clearDen r).symm⟩⟩
    change ¬ a ∣ (r.num : ℚ).den
    simpa using ha.not_dvd_one
  have van (a b : ℕ) (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b)
      (f : locAtPrime a ha →+ locAtPrime b hb) (x : locAtPrime a ha) : f x = 0 := by
    let r : ℚ := f x
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt r.num.natAbs hb.one_lt
    let m := b^n
    have hm : 0 < m := pow_pos hb.pos _
    have hx : ¬ a ∣ x.val.den := x.property
    have hy : x.val * (m : ℚ)⁻¹ ∈ locAtPrime a ha := by
      change ¬ a ∣ (x.val * (m : ℚ)⁻¹).den
      intro h
      have hd := h.trans (Rat.mul_den_dvd _ _)
      rw [Rat.inv_natCast_den_of_pos hm] at hd
      exact (ha.dvd_mul.mp hd).elim hx (fun h' =>
        (ha.coprime_iff_not_dvd.mp ((Nat.coprime_primes ha hb).mpr hab)) (ha.dvd_of_dvd_pow h'))
    let y : locAtPrime a ha := ⟨_,hy⟩
    have he : m • y = x := by
      apply Subtype.ext
      change m • (x.val * (m : ℚ)⁻¹) = x.val
      rw [nsmul_eq_mul, mul_comm, mul_assoc, inv_mul_cancel₀ (by positivity : (m : ℚ) ≠ 0), mul_one]
    let s : ℚ := f y
    have hrs : r = (m : ℚ) * s := by
      rw [← nsmul_eq_mul]
      exact congrArg Subtype.val (show f x = m • f y by rw [← map_nsmul, he])
    have heq : r.num * (s.den : ℤ) = (m : ℤ) * (s.num * r.den) := by
      have heq' : (r.num : ℚ) * s.den = (m : ℚ) * (s.num * (r.den : ℚ)) := by
        rw [← clearDen r, ← clearDen s, hrs]
        ring
      exact_mod_cast heq'
    have hd : m ∣ r.num.natAbs * s.den := by
      have hh := congrArg Int.natAbs heq
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at hh
      exact ⟨_,hh⟩
    have hc : Nat.Coprime m s.den := (hb.coprime_iff_not_dvd.mpr (f y).property).pow_left n
    have hz : r.num.natAbs = 0 := by
      by_contra h
      exact hn.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero h) (hc.dvd_of_dvd_mul_right hd))
    apply Subtype.ext
    change r = 0
    have hn0 : r.num = 0 := Int.natAbs_eq_zero.mp hz
    exact r.num_div_den.symm.trans (by rw [hn0]; simp)
  exact ⟨emb p hp, emb q hq, van p q hp hq hpq, van q p hq hp hpq.symm⟩
