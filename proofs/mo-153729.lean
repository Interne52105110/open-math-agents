import OMAStatements.S_mo_153729
import Mathlib

/-!
The range of the pointwise map is characterized coordinatewise. Rank-nullity
splits every dimension into two adjacent ranks, which cancel in the sum.
-/

open Module in
theorem OMA.solution : type_of% @OMA.S_mo_153729.main := by
  constructor
  · intro R _ ι A B C _ _ _ _ _ _ f g
    refine ⟨fun h => Finsupp.mapRange_injective f (map_zero f) h,
      fun h => Finsupp.mapRange_surjective g (map_zero g) h, ?_⟩
    intro h
    ext x
    change Finsupp.mapRange g (map_zero g) x = 0 ↔
      x ∈ Set.range (Finsupp.mapRange f (map_zero f))
    rw [Finsupp.range_mapRange, Finsupp.ext_iff]
    change (∀ i, g (x i) = 0) ↔ ∀ i, x i ∈ LinearMap.range f
    simp only [← h, LinearMap.mem_ker]
  intro k _ n V _ _ _ M _ _ _ d ε hs hz hl he hm
  have hε := ε.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top] at hε
  cases n with
  | zero =>
    rw [LinearMap.ker_eq_bot.mpr (hz rfl), finrank_bot, add_zero] at hε
    simpa using congrArg (fun a : ℕ => (a : ℤ)) hε
  | succ n =>
    rw [he (by omega)] at hε
    let r := fun j : Fin (n+1) => (finrank k (LinearMap.range (d j)) : ℤ)
    let a := fun j : Fin (n+2) => (finrank k (V j) : ℤ)
    have mid (j : Fin n) : a j.succ.castSucc = r j.castSucc + r j.succ := by
      have h := (d j.castSucc).finrank_range_add_finrank_ker
      rw [hm j.castSucc (by simp)] at h
      unfold a r
      exact_mod_cast h.symm
    have last : a (Fin.last (n+1)) = r (Fin.last n) := by
      have h := (d (Fin.last n)).finrank_range_add_finrank_ker
      rw [LinearMap.ker_eq_bot.mpr (hl _ rfl), finrank_bot, add_zero] at h
      unfold a r
      exact_mod_cast h.symm
    have start : a 0 = (finrank k M : ℤ) + r 0 := by unfold a r; exact_mod_cast hε.symm
    change _ = ∑ j : Fin (n+2), (-1 : ℤ)^j.val * a j
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, start]
    have hsum := Fin.sum_univ_castSucc (fun j : Fin (n+1) => (-1 : ℤ)^j.val * r j)
    rw [Fin.sum_univ_succ] at hsum
    simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last, pow_zero, one_mul,
      pow_succ, mul_neg_one, neg_mul] at hsum ⊢
    have hmid (i : Fin n) : a i.castSucc.succ = r i.castSucc + r i.succ := mid i
    have hend : a (Fin.last n).succ = r (Fin.last n) := last
    simp only [hmid, hend, mul_add, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    simp only [Finset.sum_neg_distrib] at hsum
    linarith
