import OMAStatements.S_mo_387185
import Mathlib

/-!
Row `i` of `A m` has its only nonzero entries at `castSucc i` and `succ i`, so
`(A m *ᵥ v) i = -2 * v (castSucc i) + v (succ i)`. Hence the kernel is spanned by `g m = (2 ^ i)`,
by induction on the index; a nonzero kernel vector `c • g m` has last coordinate `c * 2 ^ m`, whose
square is at least `4 ^ m`. Each column also has at most two nonzero entries since
`castSucc` and `succ` are injective.
-/

theorem OMA.solution : type_of% @OMA.S_mo_387185.main := by
  intro m
  have hA : ∀ (v : Fin (m + 1) → ℤ) (i : Fin m),
      (OMA.S_mo_387185.A m).mulVec v i = -2 * v (Fin.castSucc i) + v (Fin.succ i) := by
    intro v i
    have hne : Fin.castSucc i ≠ Fin.succ i := fun h => by
      have h' : i.val = i.val + 1 := congrArg Fin.val h
      omega
    have hs : ∀ j, OMA.S_mo_387185.A m i j * v j =
        (if j = Fin.castSucc i then -2 * v j else 0) + (if j = Fin.succ i then v j else 0) := by
      intro j
      simp only [OMA.S_mo_387185.A]
      by_cases h1 : j = Fin.castSucc i
      · have h2 : j ≠ Fin.succ i := by rw [h1]; exact hne
        rw [if_pos h1, if_pos h1, if_neg h2, add_zero]
      · by_cases h2 : j = Fin.succ i
        · rw [if_neg h1, if_neg h1, if_pos h2, if_pos h2, one_mul, zero_add]
        · rw [if_neg h1, if_neg h1, if_neg h2, if_neg h2, zero_mul, add_zero]
    show ∑ j, OMA.S_mo_387185.A m i j * v j = _
    rw [Finset.sum_congr rfl (fun j _ => hs j), Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq', if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]
  have ha : ∀ i : Fin m,
      (Finset.univ.filter (fun j : Fin (m + 1) => OMA.S_mo_387185.A m i j ≠ 0)).card ≤ 2 := by
    intro i
    refine le_trans (Finset.card_le_card (t := {Fin.castSucc i, Fin.succ i}) ?_)
      Finset.card_le_two
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_insert, Finset.mem_singleton]
    by_contra hc
    rw [not_or] at hc
    apply hj.2
    simp only [OMA.S_mo_387185.A]
    rw [if_neg hc.1, if_neg hc.2]
  have hb : ∀ j : Fin (m + 1),
      (Finset.univ.filter (fun i : Fin m => OMA.S_mo_387185.A m i j ≠ 0)).card ≤ 2 := by
    intro j
    have s1 : (Finset.univ.filter (fun i : Fin m => j = Fin.castSucc i)).card ≤ 1 :=
      Finset.card_le_one.mpr (fun a ha b hb => Fin.castSucc_injective m
        ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2))
    have s2 : (Finset.univ.filter (fun i : Fin m => j = Fin.succ i)).card ≤ 1 :=
      Finset.card_le_one.mpr (fun a ha b hb => Fin.succ_injective m
        ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2))
    refine le_trans (Finset.card_le_card (t := Finset.univ.filter (fun i : Fin m => j = Fin.castSucc i)
      ∪ Finset.univ.filter (fun i : Fin m => j = Fin.succ i)) ?_)
      (le_trans (Finset.card_union_le _ _) (by omega))
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_contra hc
    rw [not_or] at hc
    apply hi.2
    simp only [OMA.S_mo_387185.A]
    rw [if_neg (fun h => hc.1 ⟨Finset.mem_univ _, h⟩), if_neg (fun h => hc.2 ⟨Finset.mem_univ _, h⟩)]
  have hc : ∀ v : Fin (m + 1) → ℤ, (OMA.S_mo_387185.A m).mulVec v = 0 →
      ∃ c : ℤ, v = c • OMA.S_mo_387185.g m := by
    intro v hv
    have hrec : ∀ i : Fin m, v (Fin.succ i) = 2 * v (Fin.castSucc i) := by
      intro i
      have h := congrFun hv i
      rw [hA, Pi.zero_apply] at h
      linear_combination h
    have hk : ∀ k (hk : k < m + 1), v ⟨k, hk⟩ = 2 ^ k * v ⟨0, Nat.succ_pos m⟩ := by
      intro k
      induction k with
      | zero => intro hk; rw [pow_zero, one_mul]
      | succ k ih =>
        intro hk
        have e : v ⟨k + 1, hk⟩ = 2 * v ⟨k, by omega⟩ := hrec ⟨k, by omega⟩
        rw [e, ih (by omega)]
        ring
    refine ⟨v ⟨0, Nat.succ_pos m⟩, funext fun i => ?_⟩
    have h := hk i.val i.isLt
    rw [Pi.smul_apply, smul_eq_mul]
    exact h.trans (mul_comm _ _)
  have hd : ∀ v : Fin (m + 1) → ℤ, (OMA.S_mo_387185.A m).mulVec v = 0 → v ≠ 0 →
      (∑ i : Fin (m + 1), (v i) ^ 2) ≥ (4 : ℤ) ^ m := by
    intro v hv hne
    obtain ⟨c, hcv⟩ := hc v hv
    have hc0 : c ≠ 0 := by
      rintro rfl
      apply hne
      rw [hcv, zero_smul]
    have hlast : v (Fin.last m) = c * OMA.S_mo_387185.g m (Fin.last m) := by
      rw [hcv, Pi.smul_apply, smul_eq_mul]
    have hg : OMA.S_mo_387185.g m (Fin.last m) = 2 ^ m := rfl
    have h4 : (4 : ℤ) ^ m = (2 ^ m) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have hc1 : 1 ≤ c ^ 2 := by
      have := Int.one_le_abs hc0
      rw [← sq_abs]
      nlinarith
    have hsum : v (Fin.last m) ^ 2 ≤ ∑ i, v i ^ 2 :=
      Finset.single_le_sum (f := fun i => v i ^ 2) (fun i _ => sq_nonneg (v i))
        (Finset.mem_univ (Fin.last m))
    rw [hlast, hg] at hsum
    show (4 : ℤ) ^ m ≤ ∑ i, v i ^ 2
    calc (4 : ℤ) ^ m ≤ c ^ 2 * 4 ^ m := le_mul_of_one_le_left (by positivity) hc1
      _ = (c * 2 ^ m) ^ 2 := by rw [h4]; ring
      _ ≤ _ := hsum
  have he : (OMA.S_mo_387185.A m).mulVec (OMA.S_mo_387185.g m) = 0 := by
    funext i
    rw [hA, Pi.zero_apply]
    show -2 * (2 : ℤ) ^ i.val + 2 ^ (i.val + 1) = 0
    ring
  exact ⟨ha, hb, hc, hd, he⟩
