import OMAStatements.S_mo_336462
import Mathlib

/-!
A disagreement at the origin has distance one. Conversely, shifting a bounded disagreement set far away makes the distance small. Restriction to a finite interval encodes each bounded family.
-/

open OMA.S_mo_336462 in
theorem OMA.solution : type_of% @OMA.S_mo_336462.main := by
  classical
  intro A _
  let D := fun x y : ℤ → A => {k : ℤ | x k ≠ y k}
  have bound (s : Set ℤ) (hs : s.Finite) : ∃ N : ℕ, ∀ k ∈ s, Int.natAbs k ≤ N := by
    obtain ⟨N, hN⟩ := (hs.image Int.natAbs).bddAbove
    exact ⟨N, fun k hk => hN ⟨k, hk, rfl⟩⟩
  have iffD (x y : ℤ → A) : DoubleTail x y ↔ (D x y).Finite := by
    constructor
    · intro h
      obtain ⟨N, hn⟩ := h 1 one_pos
      apply (Set.finite_Icc (-(N : ℤ)) (N : ℤ)).subset
      intro k hk
      by_cases hl : N ≤ k.natAbs
      · have ht := hn k hl
        have hw : ∃ m : ℕ, ∃ z : ℤ, z.natAbs = m ∧ shift k x z ≠ shift k y z :=
          ⟨0, 0, rfl, by simpa [shift] using (show x k ≠ y k from hk)⟩
        have h0 : Nat.find hw = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' hw
          ⟨0, rfl, by simpa [shift] using (show x k ≠ y k from hk)⟩)
        rw [shiftDist, dif_pos hw, h0] at ht
        simp at ht
      · exact Set.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro h ε he
      obtain ⟨N, hn⟩ := bound _ h
      obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ε⁻¹ (by norm_num : (1 : ℝ) < 2)
      refine ⟨N + m, ?_⟩
      intro n hn'
      unfold shiftDist
      split
      · rename_i hw
        obtain ⟨z, hz, hne⟩ := Nat.find_spec hw
        have hk := hn (z + n) hne
        have hl : m ≤ Nat.find hw := by omega
        rw [zpow_neg, zpow_natCast, inv_lt_comm₀ (by positivity) he]
        exact hm.trans_le (pow_le_pow_right₀ (by norm_num) hl)
      · exact he
  refine ⟨iffD, ?_, ?_, ?_⟩
  · constructor
    · intro x
      rw [iffD]
      simp [D]
    · intro x y h
      apply (iffD y x).mpr
      exact ((iffD x y).mp h).subset fun _ hn he => hn he.symm
    · intro x y z h k
      apply (iffD x z).mpr
      apply (((iffD x y).mp h).union ((iffD y z).mp k)).subset
      intro i hi
      by_cases he : x i = y i
      · exact Or.inr fun e => hi (he.trans e)
      · exact Or.inl he
  · intro n x y
    rw [iffD, iffD]
    constructor
    · intro h
      apply (h.image (fun i => i - n)).subset
      intro i hi
      refine ⟨i + n, hi, add_sub_cancel_right _ _⟩
    · intro h
      apply (h.image (fun i => i + n)).subset
      intro i hi
      exact ⟨i - n, by simpa [D, shift] using hi, sub_add_cancel _ _⟩
  · intro x
    let T (n : ℕ) := {y : ℤ → A | ∀ k ∈ D x y, Int.natAbs k ≤ n}
    have ht (n : ℕ) : (T n).Countable := by
      let I := Set.Icc (-(n : ℤ)) (n : ℤ)
      let f : T n → (I → A) := fun y k => y.val k.val
      have inj : Function.Injective f := by
        intro y z he
        apply Subtype.ext
        funext k
        by_cases hk : k ∈ I
        · exact congrFun he ⟨k, hk⟩
        have hkn : n < k.natAbs := by
          simp only [I, Set.mem_Icc] at hk
          omega
        have hy : x k = y.val k := by
          by_contra hne
          exact hkn.not_ge (y.property k hne)
        have hz : x k = z.val k := by
          by_contra hne
          exact hkn.not_ge (z.property k hne)
        exact hy.symm.trans hz
      have : Finite I := Set.finite_Icc _ _
      have : Finite (T n) := Finite.of_injective f inj
      exact Set.countable_coe_iff.mp inferInstance
    apply (Set.countable_iUnion ht).mono
    intro y hy
    obtain ⟨n, hn⟩ := bound _ ((iffD x y).mp hy)
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
