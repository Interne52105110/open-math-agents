import OMAStatements.S_mo_165567
import Mathlib

/-!
Expand the squared spatial difference of the two scaled null vectors. The multiple fiber correction is positive exactly for nonempty valid lists.
-/

open OMA.S_mo_165567 in
theorem OMA.solution : type_of% @OMA.S_mo_165567.main := by
  have sumEq {r} (f : Fin r → ℤ) : sumFin f = ∑ i, f i := by
    induction r with
    | zero => simp [sumFin]
    | succ r ih => rw [sumFin, Fin.sum_univ_succ, ih]; rfl
  have vanish {r} (f : Fin r → ℤ) (h : ∑ i, f i * f i = 0) : ∀ i, f i = 0 := by
    intro i
    have e := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (f j))).mp h i
      (Finset.mem_univ _)
    exact mul_self_eq_zero.mp e
  have nz {r} (F : VecLorentz r) (hn : F ≠ lZero r) (h : lorentzDot r F F = 0) :
      F.1 ≠ 0 := by
    intro e
    rw [lorentzDot, sumEq, e, zero_mul, zero_sub, neg_eq_zero] at h
    exact hn (Prod.ext e (funext (vanish F.2 h)))
  refine ⟨?_, ?_, ?_⟩
  · intro r K F G m n hm hn eq hf hg ff gg kg
    have a := nz F hf ff
    have b := nz G hg gg
    have e : m * K.1 = n * F.1 := congrArg Prod.fst eq
    have d (i : Fin r) : m * K.2 i = n * F.2 i :=
      congrArg (fun v : VecLorentz r => v.2 i) eq
    simp only [lorentzDot, sumEq] at ff gg kg ⊢
    have fg : F.1 * G.1 - ∑ i, F.2 i * G.2 i = 0 := by
      apply mul_left_cancel₀ hn.ne'
      rw [mul_zero, mul_sub, ← mul_assoc, ← e, Finset.mul_sum]
      simp_rw [← mul_assoc, ← d, mul_assoc]
      rw [← Finset.mul_sum, ← mul_sub, kg, mul_zero]
    refine ⟨fg, pos_of_mul_pos_right ?_ hm.le, a, b, Prod.ext (mul_comm _ _) ?_⟩
    · rw [← mul_assoc, e, mul_assoc]
      exact mul_pos hn (mul_self_pos.mpr a)
    · funext i
      apply sub_eq_zero.mp
      apply vanish (fun j => G.1 * F.2 j - F.1 * G.2 j) _ i
      calc
        _ = ∑ j, (G.1^2 * (F.2 j * F.2 j) + F.1^2 * (G.2 j * G.2 j) -
            2 * F.1 * G.1 * (F.2 j * G.2 j)) := by
              apply Finset.sum_congr rfl
              intros
              ring
        _ = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum, ← Finset.mul_sum, ← sub_eq_zero.mp ff,
            ← sub_eq_zero.mp gg, ← sub_eq_zero.mp fg]
          ring
  · have aux (l : List ℕ) (h : ValidMults l) :
        0 < prodList l ∧ 0 ≤ multContrib l ∧ (0 < multContrib l ↔ l ≠ []) := by
      induction l with
      | nil => simp [prodList, multContrib]
      | cons m l ih =>
        rw [ValidMults] at h
        obtain ⟨hp, hc, _⟩ := ih h.2
        have hm : 0 < (m : ℤ) - 1 := by omega
        have ht : 0 < multContrib (m :: l) := by
          rw [multContrib]
          exact add_pos_of_pos_of_nonneg (mul_pos hm hp) (mul_nonneg (by omega) hc)
        exact ⟨mul_pos (by omega : (0 : ℤ) < m) hp, ht.le, iff_of_true ht (by simp)⟩
    have pos (g c : ℕ) (l) (h : ValidMults l) (e : 0 < 2 * (g : ℤ) - 2 + c) :
        0 < kodairaCanonNum g c l :=
      add_pos_of_pos_of_nonneg (mul_pos e (aux l h).1) (aux l h).2.1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro f
      cases f <;> simp [isSemistable, isAdditive]
    · intro f
      cases f <;> simp [fiberEuler]
      omega
    · exact fun g c l h _ => pos g c l h (by omega)
    · intro c l h
      by_cases e : 1 ≤ c
      · exact iff_of_true (pos 1 c l h (by omega)) (.inl e)
      · have : c = 0 := by omega
        subst c
        simpa [kodairaCanonNum] using (aux l h).2.2
    · exact fun c l h _ => pos 0 c l h (by omega)
    · intro l h
      simpa [kodairaCanonNum] using (aux l h).2.2
    · intro m n hm hn
      simp only [kodairaCanonNum, prodList, multContrib]
      constructor
      · rintro h ⟨rfl, rfl⟩
        norm_num at h
      · intro h
        have h1 : (2 : ℤ) ≤ m := by omega
        have h2 : (2 : ℤ) ≤ n := by omega
        have h3 : (5 : ℤ) ≤ (m : ℤ) + n := by omega
        norm_num
        linarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  · refine ⟨⟨(1, ![1, 0]), (1, ![0, 1]), by decide⟩, ⟨rfl, rfl, ?_, rfl, ?_⟩,
      ?_, ?_, by decide⟩
    · simp [isSemistable]
    · simp [isAdditive]
    · rintro u v ⟨_, _, h⟩
      have e : 0 < k3PolyDvv u v := by
        unfold k3PolyDvv
        simp only [show u*u*u*u = u^4 by ring, ← sq v]
        positivity
      exact e.ne' h
    · intro v
      unfold k3InfFiber k3InfFiberDv
      ring
