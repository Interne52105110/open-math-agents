import OMAStatements.S_mo_374875
import Mathlib

/-!
Part 1: the Euler operator factors as `x_i ∂_j = X_i ∘ D_j` where `X_i` lowers the index `i`
(multiplication by `x_i` on coefficients) and `D_j` raises the index `j` with the factor
`β_j + 1`. These satisfy the Weyl relations `[X_i, X_k] = 0`, `[D_j, D_l] = 0`,
`D_j X_i = X_i D_j + δ_ij`, from which the bracket and minor relations follow by cases on the
index coincidences; `X_i D_i` multiplies by `α_i`, giving the Euler relation.
Parts 2 and 3: the hand-rolled ring is turned into a Mathlib `Ring`, then the Casimir is computed
from the minors `e_ab e_ba = e_bb e_aa + e_aa - δ_ab e_ba`, and Part 3 is a `noncomm_ring`
identity using `e_00 e_11 = e_11 e_00`. Part 4 is commutative algebra.
-/

open OMA.S_mo_374875 in
theorem OMA.solution : type_of% @OMA.S_mo_374875.main := by
  have hsumN : ∀ (r : ℕ) (α : Fin r → ℕ), finNatSum r α = ∑ i, α i := by
    intro r
    induction r with
    | zero => intro α; rw [Finset.univ_eq_empty, Finset.sum_empty]; rfl
    | succ r ih => intro α; rw [Fin.sum_univ_castSucc, ← ih]; rfl
  have hsumZ : ∀ (r : ℕ) (α : Fin r → ℤ), finIntSum r α = ∑ i, α i := by
    intro r
    induction r with
    | zero => intro α; rw [Finset.univ_eq_empty, Finset.sum_empty]; rfl
    | succ r ih => intro α; rw [Fin.sum_univ_castSucc, ← ih]; rfl
  have hincdec : ∀ (r : ℕ) (α : Fin r → ℕ) (i : Fin r), α i ≠ 0 → incAt (decAt α i) i = α := by
    intro r α i h
    funext p
    simp only [incAt, decAt]
    split_ifs with hp
    · subst hp
      omega
    · rfl
  have hSinc : ∀ (r : ℕ) (γ : Fin r → ℕ) (j : Fin r),
      finNatSum r (incAt γ j) = finNatSum r γ + 1 := by
    intro r γ j
    rw [hsumN, hsumN]
    have h : ∀ p, incAt γ j p = γ p + if p = j then 1 else 0 := by
      intro p
      unfold incAt
      split_ifs <;> rfl
    rw [Finset.sum_congr rfl (fun p _ => h p), Finset.sum_add_distrib, Finset.sum_ite_eq',
      if_pos (Finset.mem_univ j)]
  have key : ∀ r : ℕ, ∃ (X D : Fin r → ((Fin r → ℕ) → ℤ) → (Fin r → ℕ) → ℤ),
      (∀ i j f, eulerOp i j f = X i (D j f)) ∧
      (∀ i k g, X i (X k g) = X k (X i g)) ∧
      (∀ j l g, D j (D l g) = D l (D j g)) ∧
      (∀ i j g, i ≠ j → D j (X i g) = X i (D j g)) ∧
      (∀ i g, D i (X i g) = fun β => X i (D i g) β + g β) ∧
      (∀ i g h, X i (fun β => g β + h β) = fun α => X i g α + X i h α) ∧
      (∀ i g α, X i (D i g) α = (α i : ℤ) * g α) := by
    intro r
    refine ⟨fun i g α => if α i = 0 then 0 else g (decAt α i),
      fun j g β => ((β j + 1 : ℕ) : ℤ) * g (incAt β j), fun _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i k g
      funext α
      beta_reduce
      by_cases hik : i = k
      · subst hik
        rfl
      · have e1 : decAt α i k = α k := by simp only [decAt, if_neg (Ne.symm hik)]
        have e2 : decAt α k i = α i := by simp only [decAt, if_neg hik]
        have e3 : decAt (decAt α i) k = decAt (decAt α k) i := by
          funext p
          simp only [decAt]
          split_ifs <;> simp_all
        rw [e1, e2, e3]
        split_ifs <;> rfl
    · intro j l g
      funext β
      beta_reduce
      by_cases hjl : j = l
      · subst hjl
        rfl
      · have e1 : incAt β j l = β l := by simp only [incAt, if_neg (Ne.symm hjl)]
        have e2 : incAt β l j = β j := by simp only [incAt, if_neg hjl]
        have e3 : incAt (incAt β j) l = incAt (incAt β l) j := by
          funext p
          simp only [incAt]
          split_ifs <;> simp_all
        rw [e1, e2, e3]
        ring
    · intro i j g hij
      funext β
      beta_reduce
      have e1 : incAt β j i = β i := by simp only [incAt, if_neg hij]
      have e2 : decAt β i j = β j := by simp only [decAt, if_neg (Ne.symm hij)]
      have e3 : decAt (incAt β j) i = incAt (decAt β i) j := by
        funext p
        simp only [decAt, incAt]
        split_ifs <;> simp_all
      rw [e1, e2, e3]
      split_ifs <;> ring
    · intro i g
      funext β
      beta_reduce
      have e1 : incAt β i i = β i + 1 := by simp [incAt]
      have e2 : decAt (incAt β i) i = β := by
        funext p
        simp only [decAt, incAt]
        split_ifs <;> simp_all
      rw [e1, e2, if_neg (Nat.succ_ne_zero _)]
      by_cases h0 : β i = 0
      · rw [if_pos h0, h0]
        simp
      · rw [if_neg h0, hincdec r β i h0]
        have e4 : decAt β i i = β i - 1 := by simp [decAt]
        rw [e4, Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
        push_cast
        ring
    · intro i g h
      funext α
      beta_reduce
      split_ifs <;> simp
    · intro i g α
      beta_reduce
      by_cases h0 : α i = 0
      · rw [if_pos h0, h0]
        simp
      · rw [if_neg h0, hincdec r α i h0]
        have e4 : decAt α i i = α i - 1 := by simp [decAt]
        rw [e4, Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
  have P1 : Part1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r a b c d f α
      obtain ⟨X, D, hE, hXX, hDD, hDXne, hDXeq, hXadd, -⟩ := key r
      simp only [hE]
      by_cases hbc : b = c <;> by_cases had : a = d
      · subst hbc
        subst had
        rw [hDXeq b (D a f), hDXeq a (D b f), hXadd, hXadd, if_pos rfl, if_pos rfl]
        beta_reduce
        rw [hXX a b, hDD b a]
        ring
      · subst hbc
        rw [hDXeq b (D d f), hDXne a d (D b f) had, if_pos rfl, if_neg had, hXadd]
        beta_reduce
        rw [hXX a b, hDD b d]
        ring
      · subst had
        rw [hDXne c b (D a f) (Ne.symm hbc), hDXeq a (D b f), if_neg hbc, if_pos rfl, hXadd]
        beta_reduce
        rw [hXX a c, hDD b a]
        ring
      · rw [hDXne c b (D d f) (Ne.symm hbc), hDXne a d (D b f) had, if_neg hbc, if_neg had,
          hXX a c, hDD b d]
        ring
    · intro r i j k l f α
      obtain ⟨X, D, hE, hXX, -, hDXne, hDXeq, hXadd, -⟩ := key r
      simp only [hE]
      by_cases hil : i = l <;> by_cases hik : i = k
      · subst hil
        subst hik
        ring
      · subst hil
        rw [hDXeq i (D j f), hDXne k i (D j f) (Ne.symm hik), if_pos rfl, if_neg hik, hXadd]
        beta_reduce
        rw [hXX k i]
        ring
      · subst hik
        rw [hDXne l i (D j f) (Ne.symm hil), hDXeq i (D j f), if_neg hil, if_pos rfl, hXadd]
        beta_reduce
        rw [hXX i l]
        ring
      · rw [hDXne l i (D j f) (Ne.symm hil), hDXne k i (D j f) (Ne.symm hik), if_neg hil,
          if_neg hik, hXX k l]
        ring
    · intro r f α
      obtain ⟨X, D, hE, -, -, -, -, -, hXD⟩ := key r
      rw [hsumZ, hsumN, Nat.cast_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun p _ => by rw [hE, hXD])
    · intro r n i j f hf α hα
      show (if α i = 0 then 0 else _) = 0
      split_ifs with h
      · rfl
      · have h2 : f (incAt (decAt α i) j) = 0 := by
          apply hf
          rw [hSinc, ← hSinc r (decAt α i) i, hincdec r α i h]
          exact hα
        rw [h2, mul_zero]
  have P2 : Part2 := by
    intro A m n e hsum hminor
    have hza : ∀ a, A.add a A.zero = a := fun a => (A.add_comm a A.zero).trans (A.zero_add a)
    have hcancel : ∀ x, A.add x x = x → x = A.zero := by
      intro x h
      calc x = A.add x A.zero := (hza x).symm
        _ = A.add x (A.add x (A.neg x)) := by rw [A.add_neg]
        _ = A.add (A.add x x) (A.neg x) := (A.add_assoc x x (A.neg x)).symm
        _ = A.zero := by rw [h, A.add_neg]
    have hzm : ∀ a, A.mul A.zero a = A.zero :=
      fun a => hcancel _ (by rw [← A.right_distrib, A.zero_add])
    have hmz : ∀ a, A.mul a A.zero = A.zero :=
      fun a => hcancel _ (by rw [← A.left_distrib, A.zero_add])
    let _ : Ring A.R :=
      { add := A.add
        add_assoc := A.add_assoc
        zero := A.zero
        zero_add := A.zero_add
        add_zero := hza
        nsmul := @nsmulRec A.R ⟨A.zero⟩ ⟨A.add⟩
        neg := A.neg
        zsmul := @zsmulRec A.R ⟨A.zero⟩ ⟨A.add⟩ ⟨A.neg⟩ (@nsmulRec A.R ⟨A.zero⟩ ⟨A.add⟩)
        neg_add_cancel := fun a => (A.add_comm (A.neg a) a).trans (A.add_neg a)
        add_comm := A.add_comm
        mul := A.mul
        left_distrib := A.left_distrib
        right_distrib := A.right_distrib
        zero_mul := hzm
        mul_zero := hmz
        mul_assoc := A.mul_assoc
        one := A.one
        one_mul := A.one_mul
        mul_one := A.mul_one }
    have hmul : ∀ a b : A.R, A.mul a b = a * b := fun _ _ => rfl
    have hzero : A.zero = (0 : A.R) := rfl
    have hone : A.one = (1 : A.R) := rfl
    have hsub : ∀ a b : A.R, rSub A a b = a - b := fun a b => (sub_eq_add_neg a b).symm
    have hnat : ∀ (k : ℕ) (x : A.R), rNatMul A k x = (k : A.R) * x := by
      intro k x
      induction k with
      | zero =>
        rw [Nat.cast_zero, zero_mul]
        rfl
      | succ k ih =>
        show A.add (rNatMul A k x) x = _
        rw [ih, Nat.cast_succ, add_mul, one_mul]
        rfl
    have hfin : ∀ (r : ℕ) (f : Fin r → A.R), rFinSum A r f = ∑ i, f i := by
      intro r
      induction r with
      | zero => intro f; rw [Finset.univ_eq_empty, Finset.sum_empty]; rfl
      | succ r ih => intro f; rw [Fin.sum_univ_castSucc, ← ih]; rfl
    simp only [hfin, hnat, hone, mul_one] at hsum
    simp only [hsub, hmul, hzero] at hminor
    simp only [hfin, hmul, hnat, hone]
    have hterm : ∀ a b, e a b * e b a = e b b * e a a + e a a - (if b = a then e b a else 0) := by
      intro a b
      have h := hminor a b b a
      rw [if_pos rfl] at h
      rw [add_sub_assoc, ← h]
      abel
    have hinner : ∀ a, ∑ b : Fin (m + 1), (e b b * e a a + e a a - (if b = a then e b a else 0)) =
        (n : A.R) * e a a + ((m + 1 : ℕ) : A.R) * e a a - e a a := by
      intro a
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq',
        if_pos (Finset.mem_univ a)]
    rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => hterm a b)),
      Finset.sum_congr rfl (fun a _ => hinner a), Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hsum, mul_one]
    have hc := congrArg (Int.cast : ℤ → A.R)
      (show ((n : ℤ) * n + ((m + 1 : ℕ) : ℤ) * n - n) = ((n * (n + m) : ℕ) : ℤ) by push_cast; ring)
    exact_mod_cast hc
  have P3 : Part3 := by
    intro A n e00 e01 e10 e11 h1 h2 h3
    have hza : ∀ a, A.add a A.zero = a := fun a => (A.add_comm a A.zero).trans (A.zero_add a)
    have hcancel : ∀ x, A.add x x = x → x = A.zero := by
      intro x h
      calc x = A.add x A.zero := (hza x).symm
        _ = A.add x (A.add x (A.neg x)) := by rw [A.add_neg]
        _ = A.add (A.add x x) (A.neg x) := (A.add_assoc x x (A.neg x)).symm
        _ = A.zero := by rw [h, A.add_neg]
    have hzm : ∀ a, A.mul A.zero a = A.zero :=
      fun a => hcancel _ (by rw [← A.right_distrib, A.zero_add])
    have hmz : ∀ a, A.mul a A.zero = A.zero :=
      fun a => hcancel _ (by rw [← A.left_distrib, A.zero_add])
    let _ : Ring A.R :=
      { add := A.add
        add_assoc := A.add_assoc
        zero := A.zero
        zero_add := A.zero_add
        add_zero := hza
        nsmul := @nsmulRec A.R ⟨A.zero⟩ ⟨A.add⟩
        neg := A.neg
        zsmul := @zsmulRec A.R ⟨A.zero⟩ ⟨A.add⟩ ⟨A.neg⟩ (@nsmulRec A.R ⟨A.zero⟩ ⟨A.add⟩)
        neg_add_cancel := fun a => (A.add_comm (A.neg a) a).trans (A.add_neg a)
        add_comm := A.add_comm
        mul := A.mul
        left_distrib := A.left_distrib
        right_distrib := A.right_distrib
        zero_mul := hzm
        mul_zero := hmz
        mul_assoc := A.mul_assoc
        one := A.one
        one_mul := A.one_mul
        mul_one := A.mul_one }
    have hadd : ∀ a b : A.R, A.add a b = a + b := fun _ _ => rfl
    have hmul : ∀ a b : A.R, A.mul a b = a * b := fun _ _ => rfl
    have hone : A.one = (1 : A.R) := rfl
    have hsub : ∀ a b : A.R, rSub A a b = a - b := fun a b => (sub_eq_add_neg a b).symm
    have hnat : ∀ (k : ℕ) (x : A.R), rNatMul A k x = (k : A.R) * x := by
      intro k x
      induction k with
      | zero =>
        rw [Nat.cast_zero, zero_mul]
        rfl
      | succ k ih =>
        show A.add (rNatMul A k x) x = _
        rw [ih, Nat.cast_succ, add_mul, one_mul]
        rfl
    dsimp only
    simp only [hsub, hmul, hadd, hnat, hone] at h1 h2 h3 ⊢
    rw [mul_one] at h3 ⊢
    push_cast
    rw [← h3]
    have h2' : e01 * e10 = e10 * e01 + (e00 - e11) := by
      rw [← h2]
      abel
    rw [h2', ← sub_eq_zero]
    calc _ = 2 * (e00 * e11 - e11 * e00) := by noncomm_ring
      _ = 0 := by rw [h1, sub_self, mul_zero]
  have P4 : Part4 := by
    have hb : ∀ (r : ℕ) (x ξ : Fin r → ℤ) (a b : Fin r),
        finIntSum r (fun p => symMat x ξ a p * symMat x ξ p b) =
          finIntSum r (fun p => symMat x ξ p p) * symMat x ξ a b := by
      intro r x ξ a b
      rw [hsumZ, hsumZ, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun p _ => by unfold symMat; ring)
    refine ⟨fun r x ξ i j k l => by unfold symMat; ring, hb, ?_⟩
    intro r x ξ h a b
    rw [hb, h, zero_mul]
  exact ⟨P1, P2, P3, P4⟩
