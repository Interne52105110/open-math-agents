import OMAStatements.S_mo_202177
import Mathlib

/-!
Every `CommRingData` carries a genuine `CommRing` structure (via `CommRing.ofMinimalAxioms`),
so every part reduces to ring identities: regularity cancels `f`, units give the cocycle
identities (checked by `linear_combination`), the custom sum `finSumR` is the usual
`Finset` sum, and the integer powers `rZPow` are the `zpow` of the unit `t`.
-/

open OMA.S_mo_202177 in
theorem OMA.solution : type_of% @OMA.S_mo_202177.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C f hf
    let _ : CommRing C.R := @CommRing.ofMinimalAxioms C.R ⟨C.add⟩ ⟨C.mul⟩ ⟨C.neg⟩ ⟨C.zero⟩
      ⟨C.one⟩ C.add_assoc C.zero_add C.add_left_neg C.mul_assoc C.mul_comm C.one_mul
      C.left_distrib
    have hm : ∀ a b : C.R, C.mul a b = a * b := fun _ _ => rfl
    have h0 : C.zero = 0 := rfl
    have h1 : C.one = 1 := rfl
    refine ⟨?_, ?_⟩
    · intro φ hlin hf0 x
      have e1 : φ C.one = C.zero := hf _ _ (by rw [← hlin, hf0, hm, h0, mul_zero])
      calc φ x = φ (C.mul x C.one) := by rw [hm, h1, mul_one]
        _ = C.zero := by rw [hlin, e1, hm, h0, mul_zero]
    · intro r hr
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro φ1 φ2 hφ
        funext k
        have e := congrFun hφ k
        by_cases hk : k.val = 0
        · simp only [elemModDual, if_pos hk] at e
          exact hf _ _ e
        · simp only [elemModDual, if_neg hk] at e
          exact e
      · intro u
        exact ⟨fun _ => u, rfl⟩
      · intro ψ
        constructor
        · rintro ⟨φ, rfl⟩
          exact ⟨φ ⟨0, hr⟩, rfl⟩
        · rintro ⟨q, hq⟩
          refine ⟨fun k => if k.val = 0 then q else ψ k, ?_⟩
          funext k
          by_cases hk : k.val = 0
          · have ek : k = ⟨0, hr⟩ := Fin.ext hk
            simp only [elemModDual, if_pos hk]
            rw [ek]
            exact hq.symm
          · simp only [elemModDual, if_neg hk]
      · intro φ w
        congr 1
        funext k
        by_cases hk : k.val = 0
        · simp only [elemModIncl, elemModDual, if_pos hk, hm]
          ring
        · simp only [elemModIncl, elemModDual, if_neg hk]
  · intro C fα fβ h hinv a ainv hreg hh ha' hfα
    let _ : CommRing C.R := @CommRing.ofMinimalAxioms C.R ⟨C.add⟩ ⟨C.mul⟩ ⟨C.neg⟩ ⟨C.zero⟩
      ⟨C.one⟩ C.add_assoc C.zero_add C.add_left_neg C.mul_assoc C.mul_comm C.one_mul
      C.left_distrib
    have ha : ∀ a b : C.R, C.add a b = a + b := fun _ _ => rfl
    have hm : ∀ a b : C.R, C.mul a b = a * b := fun _ _ => rfl
    have hn : ∀ a : C.R, C.neg a = -a := fun _ => rfl
    have h1 : C.one = 1 := rfl
    subst hfα
    rw [hm, h1] at hh ha'
    refine ⟨fun wα wβ e => ?_, fun ψα ψβ H => ?_, fun x => ⟨?_, ?_⟩, ?_⟩
    · have e2 : C.mul h wα = C.mul a wβ :=
        hreg _ _ (by simp only [hm] at e ⊢; linear_combination e)
      simp only [hm] at e2 ⊢
      linear_combination hinv * e2 - wα * hh
    · have e := H C.one
      simp only [hm, h1] at e ⊢
      linear_combination h * ainv * e - ψα * a * ainv * hh - ψα * ha'
    · rintro ⟨q, hq⟩
      exact ⟨C.mul h q, by rw [hq]; simp only [hm]; ring⟩
    · rintro ⟨q, hq⟩
      exact ⟨C.mul hinv q, by rw [hq]; simp only [hm]; linear_combination (-(fβ * q)) * hh⟩
    · rintro x y ⟨q, hq⟩
      exact ⟨C.mul ainv q, by
        simp only [rSub, ha, hn, hm] at hq ⊢
        linear_combination h * ainv * hq⟩
  · intro C fα fβ h hinv a ainv q0 r hr g topRowQ hh ha' hfα hg00 hg0j
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    intro gF
    let _ : CommRing C.R := @CommRing.ofMinimalAxioms C.R ⟨C.add⟩ ⟨C.mul⟩ ⟨C.neg⟩ ⟨C.zero⟩
      ⟨C.one⟩ C.add_assoc C.zero_add C.add_left_neg C.mul_assoc C.mul_comm C.one_mul
      C.left_distrib
    have ha : ∀ a b : C.R, C.add a b = a + b := fun _ _ => rfl
    have hm : ∀ a b : C.R, C.mul a b = a * b := fun _ _ => rfl
    have hn : ∀ a : C.R, C.neg a = -a := fun _ => rfl
    have h1 : C.one = 1 := rfl
    subst hfα
    rw [hm, h1] at hh ha'
    have egF : ∀ i j, gF i j = (if i.val = 0 then
        (if j.val = 0 then C.add (C.mul hinv a) (C.mul fβ q0) else topRowQ j)
        else (if j.val = 0 then C.mul (g i j) fβ else g i j)) := fun _ _ => rfl
    have hsum : ∀ (k : ℕ) (v : Fin k → C.R), finSumR C v = ∑ i, v i := by
      intro k
      induction k with
      | zero =>
        intro v
        rw [Fin.sum_univ_zero]
        rfl
      | succ k ih =>
        intro v
        rw [Fin.sum_univ_castSucc, ← ih]
        rfl
    refine ⟨fun i j => ?_, fun ψα ψβ H => ?_⟩
    · by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
      · simp only [egF, if_pos hi, if_pos hj]
        obtain rfl : i = ⟨0, hr⟩ := Fin.ext hi
        obtain rfl : j = ⟨0, hr⟩ := Fin.ext hj
        rw [hg00]
        simp only [ha, hm]
        linear_combination fβ * a * hh
      · simp only [egF, if_pos hi, if_neg hj]
        obtain rfl : i = ⟨0, hr⟩ := Fin.ext hi
        rw [hg0j j hj]
        simp only [hm, h1, mul_one]
      · simp only [egF, if_neg hi, if_pos hj]
        exact C.one_mul _
      · simp only [egF, if_neg hi, if_neg hj, hm, h1, one_mul, mul_one]
    · have E := congrFun H ⟨0, hr⟩
      have z : (0 : Fin (r' + 1)) = ⟨0, hr⟩ := Fin.ext (by simp)
      have e0 : gF ⟨0, hr⟩ ⟨0, hr⟩ = C.add (C.mul hinv a) (C.mul fβ q0) := rfl
      have es : ∀ j : Fin r', gF j.succ ⟨0, hr⟩ = C.mul (g j.succ ⟨0, hr⟩) fβ := fun _ => rfl
      simp only [matTransposeMulVec] at E
      rw [hsum, Fin.sum_univ_succ, z, e0] at E
      simp only [es, ha, hm] at E
      have hS : ∑ j : Fin r', g j.succ ⟨0, hr⟩ * fβ * ψα j.succ
          = fβ * ∑ j : Fin r', g j.succ ⟨0, hr⟩ * ψα j.succ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [hS] at E
      refine ⟨⟨-(h * ainv * (q0 * ψα ⟨0, hr⟩ + ∑ j : Fin r', g j.succ ⟨0, hr⟩ * ψα j.succ)),
        ?_⟩, ⟨-(hinv * h * ainv * (q0 * ψα ⟨0, hr⟩ +
          ∑ j : Fin r', g j.succ ⟨0, hr⟩ * ψα j.succ)), ?_⟩⟩
      · simp only [rSub, ha, hn, hm]
        linear_combination h * ainv * E - ψα ⟨0, hr⟩ * a * ainv * hh - ψα ⟨0, hr⟩ * ha'
      · simp only [rSub, ha, hn, hm]
        linear_combination h * ainv * E - ψα ⟨0, hr⟩ * a * ainv * hh - ψα ⟨0, hr⟩ * ha' +
          fβ * h * ainv * (q0 * ψα ⟨0, hr⟩ + ∑ j : Fin r', g j.succ ⟨0, hr⟩ * ψα j.succ) * hh
  · intro C t tinv ht
    let _ : CommRing C.R := @CommRing.ofMinimalAxioms C.R ⟨C.add⟩ ⟨C.mul⟩ ⟨C.neg⟩ ⟨C.zero⟩
      ⟨C.one⟩ C.add_assoc C.zero_add C.add_left_neg C.mul_assoc C.mul_comm C.one_mul
      C.left_distrib
    have hm : ∀ a b : C.R, C.mul a b = a * b := fun _ _ => rfl
    have h1 : C.one = 1 := rfl
    rw [hm, h1] at ht
    have hP : ∀ (x : C.R) (n : ℕ), rNPow C x n = x ^ n := by
      intro x n
      induction n with
      | zero => exact (pow_zero x).symm
      | succ k ih =>
        rw [show rNPow C x (k + 1) = C.mul (rNPow C x k) x from rfl, hm, ih, pow_succ]
    obtain ⟨u, hu, hui⟩ : ∃ u : C.Rˣ, (u : C.R) = t ∧ ((u⁻¹ : C.Rˣ) : C.R) = tinv :=
      ⟨⟨t, tinv, ht, by rw [mul_comm]; exact ht⟩, rfl, rfl⟩
    have hZ : ∀ n : ℤ, rZPow C t tinv n = ((u ^ n : C.Rˣ) : C.R) := by
      intro n
      cases n with
      | ofNat k =>
        rw [show rZPow C t tinv (Int.ofNat k) = rNPow C t k from rfl, hP, Int.ofNat_eq_natCast,
          zpow_natCast, Units.val_pow_eq_pow_val, hu]
      | negSucc k =>
        rw [show rZPow C t tinv (Int.negSucc k) = rNPow C tinv (k + 1) from rfl, hP,
          zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, hui]
    refine ⟨fun d m => ?_, ?_⟩
    · rw [hm, hZ, hZ, hZ, ← Units.val_mul, ← zpow_add, sub_eq_add_neg]
    · rw [hm, hZ, hZ, ← Units.val_mul, ← zpow_add, neg_zero, add_zero, zpow_one, hu]
