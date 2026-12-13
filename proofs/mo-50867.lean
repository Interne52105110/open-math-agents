import OMAStatements.S_mo_50867
import Mathlib

/-!
The first nonzero term detects a forbidden scalar commutation, and the last
term bounds the degrees in the surviving product. For the coalgebra we
check the ten coordinates directly. At the exceptional parameter, row one
of a suitable kernel vector is the determinant itself.
-/

open OMA.S_mo_50867 in
theorem OMA.solution : type_of% @OMA.S_mo_50867.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R V a b n z e q o u t s g E c hR _ _ hq hG A B C D fa fb fc fd ab ac bd cd det
    obtain ⟨⟨aa, _, za, na, bm, bc, eb, dist⟩, ne, dom⟩ := hR
    let _ : Add R := ⟨a⟩
    let _ : Mul R := ⟨b⟩
    let _ : Neg R := ⟨n⟩
    let _ : Zero R := ⟨z⟩
    let _ : One R := ⟨e⟩
    let _ : CommRing R := CommRing.ofMinimalAxioms aa za na bm bc eb dist
    obtain ⟨ou, tu, uu, sa, sb, se, sn, sd, ce, he, cz, cg, cs, cu, ct,
      gl, gr, gz, zg, top⟩ := hG
    let _ : Add V := ⟨u⟩
    let _ : Neg V := ⟨t⟩
    let _ : Zero V := ⟨o⟩
    let _ : AddGroup V := AddGroup.ofLeftAxioms uu ou tu
    have sz (v : V) : s z v = o := by
      rw [← na e, sa, sn, tu]
    have so (r : R) : s r o = o := by
      exact (congrArg (s r) (sz o).symm).trans ((sb r z o).symm.trans (by rw [show b r z = z from mul_zero r, sz]))
    have fixq (v : V) (h : v = s q v) : v = o := by
      have hh : s (a (n e) q) v = o := by rw [sa, sn, se, ← h, tu]
      exact (sd _ _ hh).resolve_left (fun w => hq ((neg_add_eq_zero.mp (show -(1 : R) + q = 0 from w)).symm))
    have vanish (X Y : ℕ → V) (hx : c X ≠ z)
        (h : (∀ m, g X Y m = s q (g Y X m)) ∨ (∀ m, g Y X m = s q (g X Y m))) :
        ∀ m, Y m = o := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        refine (sd (c X) (Y m) ?_).resolve_left hx
        apply fixq
        rcases h with l | l
        · have w := l m
          rw [gl X Y m ih, gr X Y m ih] at w
          exact w
        · have w := l m
          rw [gr X Y m ih, gl X Y m ih] at w
          exact w
    have last (X : ℕ → V) (fx : HasFiniteSupport o X) (hx : c X ≠ z) :
        ∃ d, X d ≠ o ∧ ∀ k, d < k → X k = o := by
      unfold HasFiniteSupport at fx
      refine ⟨Nat.find fx, ?_, Nat.find_spec fx⟩
      intro h
      by_cases h0 : Nat.find fx = 0
      · rw [h0] at h
        exact hx ((cz X).mpr h)
      apply Nat.find_min fx (show Nat.find fx - 1 < Nat.find fx by omega)
      intro k hk
      by_cases hk' : k = Nat.find fx
      · rw [hk']; exact h
      exact Nat.find_spec fx k (by omega)
    have low (X Y : ℕ → V) (fx : HasFiniteSupport o X) (fy : HasFiniteSupport o Y)
        (hx : c X ≠ z) (hy : c Y ≠ z) (h : ∀ m, 1 ≤ m → g X Y m = o) :
        ∀ m, 1 ≤ m → X m = o ∧ Y m = o := by
      obtain ⟨i, hi, xi⟩ := last X fx hx
      obtain ⟨j, hj, yj⟩ := last Y fy hy
      have w := top X Y i j hi xi hj yj
      have w' : ¬ 1 ≤ i + j := fun l => w (h _ l)
      exact fun m hm => ⟨xi m (by omega), yj m (by omega)⟩
    have eq := congrArg c (funext det)
    rw [cu, ct, cs, cg, cg, ce] at eq
    change c A * c D + -(q * (c B * c C)) = 1 at eq
    change (1 : R) ≠ 0 at ne
    change ∀ m, g A D m + -s q (g B C m) = E m at det
    by_cases ha : c A = 0
    · rw [ha, zero_mul, zero_add] at eq
      have hq' : q ≠ 0 := by intro l; rw [l, zero_mul, neg_zero] at eq; exact ne eq.symm
      have hb : c B ≠ 0 := by
        intro l
        rw [l, zero_mul, mul_zero, neg_zero] at eq
        exact ne eq.symm
      have hc : c C ≠ 0 := by
        intro l
        rw [l, mul_zero, mul_zero, neg_zero] at eq
        exact ne eq.symm
      have az := vanish B A hb (.inr ab)
      have dz := vanish B D hb (.inl bd)
      have l := low B C fb fc hb hc (by
        intro m hm
        have w := det m
        rw [zg A D az, he m hm] at w
        change 0 + -s q (g B C m) = 0 at w
        rw [zero_add, neg_eq_zero] at w
        exact (sd _ _ w).resolve_left hq')
      exact ⟨fun m hm => ⟨az m, (l m hm).1, (l m hm).2, dz m⟩, .inr ⟨az, dz, eq⟩⟩
    · have bz := vanish A B ha (.inl ab)
      have cz' := vanish A C ha (.inl ac)
      rw [show c B = (0 : R) from (cz B).mpr (bz 0), zero_mul, mul_zero,
        neg_zero, add_zero] at eq
      have hd : c D ≠ 0 := by intro l; rw [l, mul_zero] at eq; exact ne eq.symm
      have l := low A D fa fd ha hd (by
        intro m hm
        have w := det m
        rw [zg B C bz, so, he m hm] at w
        change g A D m + -(0 : V) = 0 at w
        rwa [neg_zero, add_zero] at w)
      exact ⟨fun m hm => ⟨(l m hm).1, bz m, cz' m, (l m hm).2⟩, .inl ⟨bz, cz', eq⟩⟩
  · have left (f : ℕ → ℤ) (m : ℕ) : polyMul polyOne f m = f m := by
      suffices ∀ k, polyMulAux polyOne f m k = f m from this m
      intro k
      induction k with
      | zero => simp [polyMulAux, polyOne]
      | succ k ih => simp [polyMulAux, ih, polyOne]
    have right (f : ℕ → ℤ) (m : ℕ) : polyMul f polyOne m = f m := by
      have aux (k : ℕ) (h : k < m) : polyMulAux f polyOne m k = 0 := by
        induction k with
        | zero =>
          cases m with
          | zero => omega
          | succ m => simp [polyMulAux, polyOne]
        | succ k ih =>
          rw [polyMulAux, ih (by omega), show m - (k + 1) = m - (k + 2) + 1 by omega]
          simp [polyOne]
      unfold polyMul
      cases m with
      | zero => simp [polyMulAux, polyOne]
      | succ m =>
        rw [polyMulAux, aux m (by omega)]
        simp [polyOne]
    have rz (m : ℕ) : polyMul polyB polyZero m = 0 := by
      suffices ∀ k, polyMulAux polyB polyZero m k = 0 from this m
      intro k
      induction k with
      | zero => simp [polyMulAux, polyZero]
      | succ k ih => rw [polyMulAux, ih]; simp [polyZero]
    refine ⟨?_, ?_, ?_, ?_, ?_, by decide⟩ <;> intro m
    · rw [left, right, one_mul]
    · rw [left, right, one_mul]
    · rw [right, left, one_mul]
    · rw [right, left, one_mul]
    · rw [left, rz, one_mul, sub_zero]
  · refine ⟨?_, ?_, ?_⟩
    · rintro m ⟨a,b,c,d⟩ h
      simp [pbwSplit, pbwCombine] at *
      omega
    · rintro ⟨a,b,c,d⟩
      simp [pbwSplit, pbwCombine]
      omega
    · intro R a b n z e q r h
      exact h
  · intro R a b n z e q r h hr
    obtain ⟨aa, _, za, na, bm, bc, eb, dist⟩ := h
    let _ : Add R := ⟨a⟩
    let _ : Mul R := ⟨b⟩
    let _ : Neg R := ⟨n⟩
    let _ : Zero R := ⟨z⟩
    let _ : One R := ⟨e⟩
    let _ : CommRing R := CommRing.ofMinimalAxioms aa za na bm bc eb dist
    change q * r = 1 at hr
    have rq : r * q = 1 := (mul_comm r q).trans hr
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 1 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * (-q) : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change (1 + r * r) * 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 1 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change r * 0 = (0 * (-q) : R)
        simp
      · change (1 + r * r) * 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 1 + r * (-q) = (0 * 0 : R)
        simp [rq]
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 1 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * (-q) : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (1 * 0 : R)
        simp
      · change 0 = (1 * 0 : R)
        simp
      · change 0 = (1 * 0 : R)
        simp
      · change 1 = (1 * 1 : R)
        simp
      · change 0 = (1 * 0 : R)
        simp
      · change -q = (1 * (-q) : R)
        simp
      · change 0 = (1 * 0 : R)
        simp
      · change 0 = (1 * 0 : R)
        simp
      · change 0 = (1 * 0 : R)
        simp
      · change 0 = (1 * 0 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 1 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * (-q) : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = ((-q) * 0 : R)
        simp
      · change 0 = ((-q) * 0 : R)
        simp
      · change r * 0 = ((-q) * 0 : R)
        simp
      · change -q = ((-q) * 1 : R)
        simp
      · change 0 = ((-q) * 0 : R)
        simp
      · change 1 + (r + -q) * (-q) = ((-q) * (-q) : R)
        linear_combination -rq
      · change r * 0 = ((-q) * 0 : R)
        simp
      · change 0 = ((-q) * 0 : R)
        simp
      · change 0 = ((-q) * 0 : R)
        simp
      · change 0 = ((-q) * 0 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 1 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * (-q) : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 1 + r * (-q) = (0 * 0 : R)
        simp [rq]
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 1 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * (-q) : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change (1 + r * r) * 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 1 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change r * 0 = (0 * (-q) : R)
        simp
      · change (1 + r * r) * 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 1 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * (-q) : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
      · change 0 = (0 * 0 : R)
        simp
    · change (0 : R) + 1 + 0 = 1
      simp
    · intro v hv
      change v 3 + -(q * v 5) = 0 at hv
      have hh : v 3 = q * v 5 := sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact hv)
      constructor
      · intro i
        fin_cases i
        · change (0 + -(q * 0) : R) = 0
          simp
        · change (0 + -(q * 0) : R) = 0
          simp
        · change (v 2 + -(q * (r * v 2)) : R) = 0
          linear_combination -v 2 * hr
        · change (v 3 + -(q * v 5) : R) = 0
          exact hv
        · change (0 + -(q * 0) : R) = 0
          simp
        · change (v 5 + -(q * (v 3 + (r + -q) * v 5)) : R) = 0
          rw [hh]
          linear_combination -v 5 * hr
        · change (v 6 + -(q * (r * v 6)) : R) = 0
          linear_combination -v 6 * hr
        · change (0 + -(q * 0) : R) = 0
          simp
        · change (0 + -(q * 0) : R) = 0
          simp
        · change (0 + -(q * 0) : R) = 0
          simp
      · intro i
        fin_cases i
        · change (0 + -(q * 0) : R) = 0
          simp
        · change (v 1 + -(q * (r * v 1)) : R) = 0
          linear_combination -v 1 * hr
        · change (0 + -(q * 0) : R) = 0
          simp
        · change (v 3 + -(q * v 5) : R) = 0
          exact hv
        · change (0 + -(q * 0) : R) = 0
          simp
        · change (v 5 + -(q * (v 3 + (r + -q) * v 5)) : R) = 0
          rw [hh]
          linear_combination -v 5 * hr
        · change (0 + -(q * 0) : R) = 0
          simp
        · change (0 + -(q * 0) : R) = 0
          simp
        · change (v 8 + -(q * (r * v 8)) : R) = 0
          linear_combination -v 8 * hr
        · change (0 + -(q * 0) : R) = 0
          simp
    · intro k hk
      change k * (1 + q * q) = 1 at hk
      constructor
      · intro v
        let l := k * (v 3 + -(q * v 5))
        constructor
        · change (v 3 + -(l * 1)) + -(q * (v 5 + -(l * -q))) = 0
          unfold l
          linear_combination (q * v 5 - v 3) * hk
        · intro i
          change v i + -(l * det2Vec n z e q i) + l * det2Vec n z e q i = v i
          rw [add_assoc, neg_add_cancel, add_zero]
      · change k * q + -(q * k) = 0 ∧ -(k * q) + (0 + k * q + 0) = 0 ∧
          -(k * q) + k * q = 0 ∧ q * (k * q) + k = 1
        refine ⟨by ring, by ring, by ring, ?_⟩
        linear_combination hk
    · rintro hq ne ⟨ψ, add, mul, hd, ker⟩
      change 1 + q * q = 0 at hq
      have ri : r = -q := by linear_combination r * hq - q * hr
      let D := det2Vec n z e q
      let U := basis10 z e 1
      let v := fun i => U i + (-ψ U) * D i
      have hv : ψ v = z := by
        change ψ (fun i => a (U i) (b (n (ψ U)) (D i))) = z
        rw [add, mul, show ψ D = e from hd]
        change ψ U + -ψ U * 1 = 0
        simp
      have hrow : (fun j => delta2 a b n z e q r v 1 j) = D := by
        have v0 : v 0 = 0 := by change (0 : R) + -ψ U * 0 = 0; simp
        have v1 : v 1 = 1 := by change (1 : R) + -ψ U * 0 = 1; simp
        have v4 : v 4 = 0 := by change (0 : R) + -ψ U * 0 = 0; simp
        funext j
        fin_cases j
        · rfl
        · rfl
        · change (1 + r * r) * v 0 = 0
          rw [v0, mul_zero]
        · exact v1
        · rfl
        · change r * v 1 = -q
          rw [v1, mul_one, ri]
        · change (1 + r * r) * v 4 = 0
          rw [v4, mul_zero]
        · rfl
        · rfl
        · rfl
      have bad := ker v hv 1
      rw [hrow] at bad
      exact ne (hd.symm.trans bad)
  · intro n
    induction n using Nat.twoStepInduction with
    | zero => decide
    | one => decide
    | more n ih _ =>
      rw [peterWeylDimSum, Nat.mul_add 6 _ (peterWeylDimSum n), ih]
      ring
