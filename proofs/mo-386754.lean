import OMAStatements.S_mo_386754
import Mathlib

/-!
Count the kernel of each nonzero linear functional by dimension. Symmetry
doubles the cost of each bad parameter. The generating matrix replaces
one row of the identity, and its exceptional equation is a divisibility test.
-/

open OMA.S_mo_386754 Matrix Finset in
theorem OMA.solution : type_of% @OMA.S_mo_386754.main := by
  classical
  have count : ∀ (p n : ℕ) [Fact p.Prime] (S : Finset (Fin n → ℤ)),
      (∀ x ∈ S, ∃ i, (x i : ZMod p) ≠ 0) →
      ∑ a ∈ (univ : Finset (Fin n → ZMod p)).erase 0,
        (S.filter (fun x => modLattice a x)).card = S.card * (p ^ (n - 1) - 1) := by
    intro p n hp S hS
    simp_rw [card_filter]
    rw [sum_comm]
    rw [show S.card * (p ^ (n - 1) - 1) = ∑ _x ∈ S, (p ^ (n - 1) - 1) by simp]
    apply sum_congr rfl
    intro x hx
    obtain ⟨i, hi⟩ := hS x hx
    let f : Module.Dual (ZMod p) (Fin n → ZMod p) :=
      { toFun := fun a => ∑ j, a j * (x j : ZMod p)
        map_add' := by intros; simp [add_mul, sum_add_distrib]
        map_smul' := by intros; simp [mul_sum, mul_assoc] }
    have hf : f ≠ 0 := by
      intro he
      have hh := DFunLike.congr_fun he (Pi.single i 1)
      apply hi
      simpa [f, Pi.single_apply] using hh
    have hr := Module.Dual.finrank_ker_add_one_of_ne_zero hf
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hr
    rw [← card_filter, filter_erase, card_erase_of_mem (by simp [modLattice])]
    congr 1
    rw [← Fintype.card_subtype]
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (LinearMap.ker f) = _
    rw [Nat.card_eq_fintype_card]
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card, show
      Module.finrank (ZMod p) (LinearMap.ker f) = n - 1 by omega]
  have size : ∀ (p n : ℕ) [Fact p.Prime],
      ((univ : Finset (Fin n → ZMod p)).erase 0).card = p ^ n - 1 := by
    intro p n hp
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
  have mat : ∀ (p n : ℕ) [Fact p.Prime] (a : Fin n → ZMod p) (k : Fin n),
      a k ≠ 0 → (genMatrix a k).det = (p : ℤ) ∧
        ∀ x, modLattice a x ↔ ∃ z, genMatrix a k *ᵥ z = x := by
    intro p n hp a k hk
    let A := genMatrix a k
    have off (i : Fin n) (hi : i ≠ k) (j : Fin n) :
        A i j = if i = j then 1 else 0 := by
      by_cases hj : j = k
      · subst j; simp [A, genMatrix, hi]
      · simp [A, genMatrix, hi, hj]
    constructor
    · have hA : A = (1 : Matrix (Fin n) (Fin n) ℤ).updateRow k
          (∑ i, A k i • (1 : Matrix (Fin n) (Fin n) ℤ) i) := by
        ext i j
        by_cases hi : i = k
        · subst i
          simp [Finset.sum_apply, Matrix.one_apply]
        · rw [off i hi, updateRow_ne hi, Matrix.one_apply]
      change A.det = _
      rw [hA, det_updateRow_sum, det_one]
      simp [A, genMatrix]
    intro x
    let s (v : Fin n → ℤ) := ∑ j ∈ univ.erase k, (((a k)⁻¹ * a j).val : ℤ) * v j
    have crit : modLattice a x ↔ (p : ℤ) ∣ x k + s x := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← mul_eq_zero_iff_left hk]
      unfold modLattice
      rw [← add_sum_erase _ _ (mem_univ k)]
      simp [s, mul_sum, ← mul_assoc, hk]
    have row (v : Fin n → ℤ) : (A *ᵥ v) k = p * v k - s v := by
      change ∑ j, A k j * v j = _
      rw [← add_sum_erase _ _ (mem_univ k), sub_eq_add_neg, ← sum_neg_distrib]
      congr 1
      · simp [A, genMatrix]
      · apply sum_congr rfl
        intro j hj
        have h := (mem_erase.mp hj).1
        simp [A, genMatrix, h, Ne.symm h]
    have other (v : Fin n → ℤ) (i) (hi : i ≠ k) : (A *ᵥ v) i = v i := by
      change ∑ j, A i j * v j = _
      simp [off i hi]
    rw [crit]
    constructor
    · rintro ⟨b, hb⟩
      let v := Function.update x k b
      have hs : s v = s x := by
        apply sum_congr rfl
        intro j hj
        rw [show v j = x j from Function.update_of_ne (mem_erase.mp hj).1 _ _]
      refine ⟨v, ?_⟩
      funext i
      by_cases hi : i = k
      · subst i
        change (A *ᵥ v) k = _
        rw [row, hs, show v k = b from Function.update_self ..]
        omega
      · exact (other v i hi).trans (Function.update_of_ne hi _ _)
    · rintro ⟨v, rfl⟩
      have hs : s (A *ᵥ v) = s v := by
        apply sum_congr rfl
        intro j hj
        rw [other v j (mem_erase.mp hj).1]
      refine ⟨v k, ?_⟩
      change (A *ᵥ v) k + s (A *ᵥ v) = _
      rw [row, hs, sub_add_cancel]
  have bound {α : Type} (s : Finset α) (f : α → ℕ) (b : ℕ)
      (h : ∀ i ∈ s, b ≤ f i) : s.card * b ≤ ∑ i ∈ s, f i := by
    simpa using sum_le_sum h
  refine ⟨count, ?_, ?_, ?_, mat, ?_⟩
  · intro p n hp S hS h
    by_contra! hn
    rw [← count p n S hS, ← size p n] at h
    apply h.not_ge
    rw [← Nat.mul_one ((univ : Finset (Fin n → ZMod p)).erase 0).card]
    apply bound
    intro a ha
    obtain ⟨x, hx, hax⟩ := hn a (mem_erase.mp ha).1
    exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hax⟩⟩
  · intro p n hp hn S hS hneg hz hcard
    by_contra! h
    have low : (p ^ n - 1) * 2 ≤ S.card * (p ^ (n - 1) - 1) := by
      rw [← count p n S hS, ← size p n]
      apply bound
      intro a ha
      obtain ⟨x, hx, hax⟩ := h a (mem_erase.mp ha).1
      refine one_lt_card.mpr ⟨x, mem_filter.mpr ⟨hx, hax⟩, -x, mem_filter.mpr
        ⟨hneg x hx, ?_⟩, ?_⟩
      · simpa [modLattice] using hax
      · intro he
        apply hz
        have hx0 : x = 0 := by
          funext i
          have hi := congrFun he i
          change x i = -x i at hi
          change x i = 0
          omega
        rwa [← hx0]
    have pp := hp.out.one_lt
    have he : p ^ n = p * p ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
    have hb := low.trans (Nat.mul_le_mul_right _ hcard)
    have pos : 0 < p ^ (n - 1) := pow_pos hp.out.pos _
    have big : p ≤ p * p ^ (n - 1) := Nat.le_mul_of_pos_right _ pos
    rw [he, Nat.mul_sub, mul_one, mul_assoc] at hb
    omega
  · intro p n hp a x k hk
    have h : (k : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp hk
    unfold modLattice
    simp_rw [Int.cast_mul, mul_left_comm (a _) (k : ZMod p), ← mul_sum]
    simp [h]
  · let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let a : Fin 2 → ZMod 5 := fun i => if i.val = 0 then 1 else 2
    refine ⟨(mat 5 2 a 0 (by decide)).1, ?_⟩
    intro x hx hn
    have he : (x 0 : ZMod 5) + 2 * x 1 = 0 := by
      simpa [modLattice, Fin.sum_univ_two, a] using (show modLattice a x from hx)
    have hd : (5 : ℤ) ∣ x 0 ^ 2 + x 1 ^ 2 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
      push_cast
      rw [eq_neg_of_add_eq_zero_left he]
      calc
        _ = (x 1 : ZMod 5) ^ 2 * 5 := by ring
        _ = 0 := by rw [show (5 : ZMod 5) = 0 by decide, mul_zero]
    apply Int.le_of_dvd _ hd
    by_contra! h
    apply hn
    funext i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
