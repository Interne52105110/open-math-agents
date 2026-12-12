import OMAStatements.S_mo_176798
import Mathlib

/-!
Negabinary: `N s = ∑_{i ∈ s} (-2)^i` satisfies `N s = [0 ∈ s] - 2 N s'` with `s'` the shift of
`s`; parity and induction give injectivity, and writing `n = b - 2m` gives surjectivity.
For a ring `R` with such a generator `x`, put `y = x + 2`; the relation gives `x y = y x = y`,
so `x^i = (-2)^i + c_i y` with `3 c_i = 1 - (-2)^i`, and `g s = N s + C y` with
`3 C = #s - N s`. Choosing `g s = -y` gives `(#s + 3) y = 0` and `(#s + 3) N s = 0` in `R`.
If `N s ≠ 0`, `R` has positive characteristic and is the image of `ZMod c × ZMod c`, hence finite,
contradicting the injectivity of `g`; otherwise `s = ∅` and `y = 0`. Then `x = -2` and the
integer cast is bijective, since it agrees with `g` through `N`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_176798.main := by
  obtain ⟨Nf, hNf⟩ : ∃ Nf : Finset ℕ → ℤ, ∀ s, Nf s = ∑ i ∈ s, (-2 : ℤ) ^ i := ⟨_, fun _ => rfl⟩
  have hmapN : ∀ s : Finset ℕ, Nf (s.map ⟨Nat.succ, Nat.succ_injective⟩) = -2 * Nf s := by
    intro s
    rw [hNf, hNf, Finset.sum_map, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      show (-2 : ℤ) ^ (i + 1) = -2 * (-2) ^ i
      ring
  have hins : ∀ s : Finset ℕ, Nf (insert 0 (s.map ⟨Nat.succ, Nat.succ_injective⟩)) =
      1 + Nf (s.map ⟨Nat.succ, Nat.succ_injective⟩) := by
    intro s
    rw [hNf, hNf, Finset.sum_insert (by simp), pow_zero]
  have hdec : ∀ s : Finset ℕ, Nf s = (if 0 ∈ s then 1 else 0) +
      -2 * Nf (s.preimage Nat.succ Nat.succ_injective.injOn) := by
    intro s
    have hsplit : s.filter (fun i => ¬ i = 0) =
        (s.preimage Nat.succ Nat.succ_injective.injOn).map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext x
      rw [Finset.mem_filter, Finset.mem_map]
      constructor
      · rintro ⟨hx, h0⟩
        obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
        exact ⟨a, Finset.mem_preimage.2 hx, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨Finset.mem_preimage.1 ha, Nat.succ_ne_zero a⟩
    rw [← hmapN, ← hsplit, hNf, hNf, ← Finset.sum_filter_add_sum_filter_not s (fun i => i = 0),
      Finset.filter_eq']
    congr 1
    split_ifs <;> simp
  have hinjN : Function.Injective Nf := by
    have key : ∀ m : ℕ, ∀ s t : Finset ℕ, s ⊆ Finset.range m → t ⊆ Finset.range m →
        Nf s = Nf t → s = t := by
      intro m
      induction m with
      | zero =>
        intro s t hs ht _
        rw [Finset.range_zero, Finset.subset_empty] at hs ht
        rw [hs, ht]
      | succ m ih =>
        intro s t hs ht h
        rw [hdec s, hdec t] at h
        have hsub : ∀ u : Finset ℕ, u ⊆ Finset.range (m + 1) →
            u.preimage Nat.succ Nat.succ_injective.injOn ⊆ Finset.range m := by
          intro u hu i hi
          have := hu (Finset.mem_preimage.1 hi)
          rw [Finset.mem_range] at this ⊢
          omega
        have h0 : (0 ∈ s ↔ 0 ∈ t) ∧ Nf (s.preimage Nat.succ Nat.succ_injective.injOn) =
            Nf (t.preimage Nat.succ Nat.succ_injective.injOn) := by
          by_cases h1 : 0 ∈ s <;> by_cases h2 : 0 ∈ t
          · rw [if_pos h1, if_pos h2] at h
            exact ⟨iff_of_true h1 h2, by omega⟩
          · rw [if_pos h1, if_neg h2] at h
            omega
          · rw [if_neg h1, if_pos h2] at h
            omega
          · rw [if_neg h1, if_neg h2] at h
            exact ⟨iff_of_false h1 h2, by omega⟩
        have hst := ih _ _ (hsub s hs) (hsub t ht) h0.2
        ext x
        rcases x with _ | a
        · exact h0.1
        · have e : a ∈ s.preimage Nat.succ Nat.succ_injective.injOn ↔
              a ∈ t.preimage Nat.succ Nat.succ_injective.injOn := by rw [hst]
          rwa [Finset.mem_preimage, Finset.mem_preimage] at e
    intro s t h
    exact key _ s t ((Finset.subset_union_left).trans (Finset.subset_range_sup_succ (s ∪ t)))
      ((Finset.subset_union_right).trans (Finset.subset_range_sup_succ (s ∪ t))) h
  have hsurjK : ∀ k : ℕ, ∀ n : ℤ, -(k : ℤ) ≤ n → n ≤ k → ∃ s, Nf s = n := by
    intro k
    induction k with
    | zero =>
      intro n h1 h2
      obtain rfl : n = 0 := by omega
      exact ⟨∅, by rw [hNf, Finset.sum_empty]⟩
    | succ k ih =>
      intro n h1 h2
      by_cases hn : -(k : ℤ) ≤ n ∧ n ≤ k
      · exact ih n hn.1 hn.2
      by_cases hp : n = 1
      · subst hp
        exact ⟨{0}, by rw [hNf, Finset.sum_singleton, pow_zero]⟩
      by_cases hm : n = -1
      · subst hm
        refine ⟨{0, 1}, ?_⟩
        rw [hNf, Finset.sum_pair (by norm_num)]
        norm_num
      push_cast at h1 h2
      rcases Int.emod_two_eq_zero_or_one n with hb | hb
      · obtain ⟨s, hs⟩ := ih (-(n / 2)) (by omega) (by omega)
        refine ⟨s.map ⟨Nat.succ, Nat.succ_injective⟩, ?_⟩
        rw [hmapN, hs]
        omega
      · obtain ⟨s, hs⟩ := ih ((1 - n) / 2) (by omega) (by omega)
        refine ⟨insert 0 (s.map ⟨Nat.succ, Nat.succ_injective⟩), ?_⟩
        rw [hins, hmapN, hs]
        omega
  have hsurjN : Function.Surjective Nf := by
    intro n
    have habs : ((n.natAbs : ℕ) : ℤ) = |n| := Int.natCast_natAbs n
    exact hsurjK n.natAbs n (by rw [habs]; exact neg_abs_le n) (by rw [habs]; exact le_abs_self n)
  have hfun : (fun s : Finset ℕ => ∑ i ∈ s, (-2 : ℤ) ^ i) = Nf := funext fun s => (hNf s).symm
  refine ⟨?_, by norm_num, ?_⟩
  · show Function.Bijective (fun s : Finset ℕ => ∑ i ∈ s, (-2 : ℤ) ^ i)
    rw [hfun]
    exact ⟨hinjN, hsurjN⟩
  intro R _ x hgen hrel
  obtain ⟨g, hg⟩ : ∃ g : Finset ℕ → R, ∀ s, g s = ∑ i ∈ s, x ^ i := ⟨_, fun _ => rfl⟩
  have hgb : Function.Bijective g := by
    have : g = fun s : Finset ℕ => ∑ i ∈ s, x ^ i := funext hg
    rw [this]
    exact hgen
  have hx2 : x ^ 2 = 1 + 1 - x := by
    rw [hrel]
    abel
  have hxy : x * (x + (1 + 1)) = x + (1 + 1) := by
    rw [mul_add, ← pow_two, mul_add, mul_one, hx2]
    abel
  have hyx : (x + (1 + 1)) * x = x + (1 + 1) := by
    rw [add_mul, ← pow_two, add_mul, one_mul, hx2]
    abel
  have hyy : (x + (1 + 1)) * (x + (1 + 1)) = (3 : ℤ) • (x + (1 + 1)) := by
    rw [mul_add (x + (1 + 1)) x, hyx, mul_add, mul_one]
    module
  have hpow : ∀ i : ℕ, ∃ c : ℤ, x ^ i = ((-2 : ℤ) ^ i) • (1 : R) + c • (x + (1 + 1)) ∧
      3 * c = 1 - (-2) ^ i := by
    intro i
    induction i with
    | zero => exact ⟨0, by simp, by norm_num⟩
    | succ i ih =>
      obtain ⟨c, hc, h3⟩ := ih
      refine ⟨(-2) ^ i + c, ?_, by rw [pow_succ]; linarith⟩
      rw [pow_succ, hc, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, hyx]
      module
  have hset : ∀ s : Finset ℕ, ∃ C : ℤ, g s = (Nf s) • (1 : R) + C • (x + (1 + 1)) ∧
      3 * C = (s.card : ℤ) - Nf s := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by rw [hg, hNf, Finset.sum_empty, Finset.sum_empty]; simp, by
        rw [hNf, Finset.sum_empty, Finset.card_empty]; norm_num⟩
    | insert a s ha ih =>
      obtain ⟨C, hC, h3⟩ := ih
      obtain ⟨c, hc, h3'⟩ := hpow a
      refine ⟨c + C, ?_, ?_⟩
      · rw [hg, Finset.sum_insert ha, ← hg, hC, hc, hNf (insert a s), Finset.sum_insert ha,
          ← hNf s]
        module
      · rw [Finset.card_insert_of_notMem ha, hNf (insert a s), Finset.sum_insert ha, ← hNf s]
        push_cast
        linarith
  have hy0 : x + (1 + 1) = 0 := by
    obtain ⟨s, hs⟩ := hgb.2 (-(x + (1 + 1)))
    obtain ⟨C, hC, h3⟩ := hset s
    rw [hs] at hC
    have hd : ((s.card : ℤ) + 3) • (x + (1 + 1)) = 0 := by
      have e := congrArg (fun r => r * (x + (1 + 1))) hC
      rw [add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, hyy, neg_mul, hyy] at e
      have e2 : ((s.card : ℤ) + 3) • (x + (1 + 1)) =
          (Nf s + 3 * C + 3) • (x + (1 + 1)) := by
        rw [h3]
        congr 1
        ring
      rw [e2]
      have e3 : (Nf s + 3 * C + 3) • (x + (1 + 1)) =
          Nf s • (x + (1 + 1)) + C • (3 : ℤ) • (x + (1 + 1)) + (3 : ℤ) • (x + (1 + 1)) := by
        module
      rw [e3, ← e]
      abel
    by_cases hN : Nf s = 0
    · have hs0 : s = ∅ := hinjN (by rw [hN, hNf, Finset.sum_empty])
      rw [hs0, hg, Finset.sum_empty] at hs
      exact neg_eq_zero.1 hs.symm
    · exfalso
      have hM : (((s.card : ℤ) + 3) * Nf s : ℤ) • (1 : R) = 0 := by
        have e : Nf s • (1 : R) = (-(C + 1)) • (x + (1 + 1)) := by
          have e0 : Nf s • (1 : R) =
              (Nf s • (1 : R) + C • (x + (1 + 1))) - C • (x + (1 + 1)) := by abel
          rw [e0, ← hC]
          module
        rw [mul_smul, e, ← mul_smul, mul_comm, mul_smul, hd, smul_zero]
      rw [Int.smul_one_eq_cast] at hM
      have hMne : ((s.card : ℤ) + 3) * Nf s ≠ 0 :=
        mul_ne_zero (by omega) hN
      have hdvd : (ringChar R : ℤ) ∣ ((s.card : ℤ) + 3) * Nf s :=
        (CharP.intCast_eq_zero_iff R (ringChar R) _).1 hM
      have hc0 : ringChar R ≠ 0 := by
        intro h0
        rw [h0, Nat.cast_zero, zero_dvd_iff] at hdvd
        exact hMne hdvd
      have : NeZero (ringChar R) := ⟨hc0⟩
      have hFs : Function.Surjective (fun p : ZMod (ringChar R) × ZMod (ringChar R) =>
          (ZMod.cast p.1 : R) + (ZMod.cast p.2 : R) * (x + (1 + 1))) := by
        intro r
        obtain ⟨t, rfl⟩ := hgb.2 r
        obtain ⟨C', hC', -⟩ := hset t
        refine ⟨((Nf t : ZMod (ringChar R)), (C' : ZMod (ringChar R))), ?_⟩
        rw [hC', Int.smul_one_eq_cast, zsmul_eq_mul]
        simp only [ZMod.cast_intCast']
      have : Finite R := Finite.of_surjective _ hFs
      have : Finite (Finset ℕ) := Finite.of_injective g hgb.1
      exact not_finite (Finset ℕ)
  have hcast : ∀ s, g s = ((Nf s : ℤ) : R) := by
    intro s
    obtain ⟨C, hC, -⟩ := hset s
    rw [hC, hy0, smul_zero, add_zero, Int.smul_one_eq_cast]
  have hbij : Function.Bijective (Int.castRingHom R) := by
    refine ⟨fun a b hab => ?_, fun r => ?_⟩
    · obtain ⟨s, rfl⟩ := hsurjN a
      obtain ⟨t, rfl⟩ := hsurjN b
      have : g s = g t := by
        rw [hcast, hcast]
        exact hab
      rw [hgb.1 this]
    · obtain ⟨s, rfl⟩ := hgb.2 r
      exact ⟨Nf s, (hcast s).symm⟩
  refine ⟨RingEquiv.ofBijective _ hbij, ?_⟩
  show ((-2 : ℤ) : R) = x
  rw [Int.cast_neg, Int.cast_ofNat, ← one_add_one_eq_two]
  exact neg_eq_of_add_eq_zero_left hy0
