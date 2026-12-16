import OMAStatements.S_mo_292055
import Mathlib

/-!
Cauchy-Schwarz gives negativity perpendicular to a positive class. Split each
relation into positive and negative parts and use the ample class to force both
to vanish. Project away the time coordinate for the rank bound and exhibit eight roots.
-/

set_option maxHeartbeats 1000000 in
open OMA.S_mo_292055 in
theorem OMA.solution : type_of% @OMA.S_mo_292055.main := by
  have sf {n : ℕ} (f : Fin n → ℤ) : sumFin n f = ∑ i, f i := by
    induction n with
    | zero => simp [sumFin]
    | succ n ih => rw [sumFin, ih, Fin.sum_univ_castSucc]
  have sym {m : ℕ} (H D : NSVec m) : inter H D = inter D H := by
    simp [inter, mul_comm]
  have lin {m : ℕ} (H D E : NSVec m) (a b : ℤ) :
      inter H (fun j => a * D j - b * E j) = a * inter H D - b * inter H E := by
    simp only [inter, sf, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    simp only [mul_left_comm a, mul_left_comm b]
    ring
  have orth {m : ℕ} (H D : NSVec m) (hp : selfInter H > 0) (ho : inter H D = 0) :
      selfInter D ≤ 0 ∧ (selfInter D = 0 ↔ ∀ i, D i = 0) := by
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin m => H i.succ) (fun i => D i.succ)
    simp only [selfInter, inter, sf, sub_eq_zero] at hp ho ⊢
    rw [← ho, mul_pow] at cs
    simp only [sq] at cs
    let s (X : NSVec m) := ∑ i : Fin m, X i.succ * X i.succ
    change 0 < H 0 * H 0 - s H at hp
    change H 0 * H 0 * (D 0 * D 0) ≤ s H * s D at cs
    have nonneg (X : NSVec m) : 0 ≤ s X :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have pos : 0 < H 0 * H 0 := by linarith [nonneg H]
    change D 0 * D 0 - s D ≤ 0 ∧ (D 0 * D 0 = s D ↔ _)
    constructor
    · apply sub_nonpos.mpr
      exact le_of_mul_le_mul_left (cs.trans
        (mul_le_mul_of_nonneg_right (by linarith : s H ≤ H 0 * H 0) (nonneg D))) pos
    · constructor
      · intro e
        rw [e] at cs
        have z : s D = 0 := by nlinarith [nonneg D]
        intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · exact mul_self_eq_zero.mp (e.trans z)
        · have le : D i.succ * D i.succ ≤ s D :=
            Finset.single_le_sum (f := fun l : Fin m => D l.succ * D l.succ)
              (fun _ _ => mul_self_nonneg _) (Finset.mem_univ _)
          nlinarith
      · intro h
        simp [s, h]
  have lc {m r : ℕ} (H : NSVec m) (a : Fin r → ℤ) (C : Fin r → NSVec m) :
      inter H (linComb a C) = ∑ i, a i * inter H (C i) := by
    simp only [inter, linComb, sf, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      ring
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
  have parity (x : ℤ) : 2 ∣ x*x-x := by
    obtain ⟨k,h⟩ : ∃ k : ℤ, x = 2*k ∨ x = 2*k+1 := ⟨x/2, by omega⟩
    rcases h with rfl | rfl
    · exact ⟨2*k*k-k, by ring⟩
    · exact ⟨2*k*k+k, by ring⟩
  have char (m : ℕ) (v : NSVec m) :
      ∃ t, selfInter v - inter (fun i => if i.val = 0 then 3 else 1) v = 2 * t := by
    simp only [selfInter, inter, sf, Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, one_mul]
    rw [sub_sub_sub_comm]
    have h : 2 ∣ v 0 * v 0 - 3 * v 0 := by
      obtain ⟨k,hk⟩ := parity (v 0)
      exact ⟨k-v 0, by linarith⟩
    have hs : (2 : ℤ) ∣ ∑ i : Fin m, (v i.succ * v i.succ - v i.succ) :=
      Finset.dvd_sum fun _ _ => parity _
    rw [Finset.sum_sub_distrib] at hs
    exact dvd_sub h hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m H D hp
    refine ⟨?_, orth H D hp⟩
    let v : NSVec m := fun i => inter H H * D i - inter H D * H i
    have hv : inter H v = 0 := by unfold v; rw [lin]; ring
    have h := (orth H v hp hv).1
    change inter v (fun i => inter H H * D i - inter H D * H i) ≤ 0 at h
    rw [lin, sym v D, sym v H, hv, show inter D v =
      inter H H * inter D D - inter H D * inter D H by unfold v; rw [lin], sym D H] at h
    change 0 < inter H H at hp
    rw [mul_zero, sub_zero] at h
    unfold selfInter
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h hp)
  · intro m S C h
    obtain ⟨h1,h2,_⟩ := h
    omega
  · constructor
    · exact ⟨⟨by decide, fun i => if i.val = 0 then 3 else 1, fun _ => 1,
        by decide, char 0, by decide, by decide⟩⟩
    · intro S C
      have h : 0 ≤ selfInter C := by simpa [selfInter, inter, sumFin] using mul_self_nonneg (C 0)
      exact ⟨fun ⟨e,hk,_⟩ => by omega, h⟩
  · intro m r S C h
    have hp : selfInter S.K > 0 := by rw [S.K_sq]; have := S.m_le_eight; omega
    have ko (a : Fin r → ℤ) : inter S.K (linComb a C) = 0 := by
      rw [lc]
      apply Finset.sum_eq_zero
      intro i _
      obtain ⟨⟨e,_,_⟩,es⟩ := h.1 i
      rw [show inter S.K (C i) = 0 by omega, mul_zero]
    have li : IsZLinIndep C := by
      intro a ha
      let p (i) := max (a i) 0
      let q (i) := max (-a i) 0
      have eq : linComb p C = linComb q C := by
        funext j
        apply sub_eq_zero.mp
        rw [← ha j, linComb, linComb, linComb, sf, sf, sf, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [← sub_mul, show p i - q i = a i by unfold p q; omega]
      have hpos : 0 ≤ inter (linComb p C) (linComb q C) := by
        rw [lc]
        apply Finset.sum_nonneg
        intro i _
        rw [sym, lc, Finset.mul_sum]
        apply Finset.sum_nonneg
        intro j _
        by_cases hij : i = j
        · subst j
          by_cases hi : 0 ≤ a i
          · simp [q, hi]
          · simp [p, le_of_not_ge hi]
        · exact mul_nonneg (le_max_right _ _) (mul_nonneg (le_max_right _ _) (h.2 i j hij))
      rw [← eq] at hpos
      have aux := orth S.K (linComb p C) hp (ko p)
      have z := aux.2.mp (le_antisymm aux.1 hpos)
      have vanish (b : Fin r → ℤ) (hb : ∀ i, 0 ≤ b i) (e : linComb b C = linComb p C)
          (i : Fin r) : b i = 0 := by
        have t : inter S.H (linComb b C) = 0 := by rw [e]; simp [inter, z, sf]
        rw [lc] at t
        have le : b i * inter S.H (C i) ≤ 0 :=
          (Finset.single_le_sum (f := fun j => b j * inter S.H (C j))
            (fun j _ => mul_nonneg (hb j) (h.1 j).1.2.2.le) (Finset.mem_univ i)).trans t.le
        exact le_antisymm (nonpos_of_mul_nonpos_left le (h.1 i).1.2.2) (hb i)
      intro i
      have h1 := vanish p (fun _ => le_max_right _ _) rfl i
      have h2 := vanish q (fun _ => le_max_right _ _) eq.symm i
      unfold p at h1
      unfold q at h2
      omega
    refine ⟨li, ?_⟩
    have lind : LinearIndependent ℤ (fun i j => C i (Fin.succ (j : Fin m))) := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      apply li
      have tail (j : Fin m) : linComb a C j.succ = 0 := by
        simpa [linComb, sf, Finset.sum_apply, smul_eq_mul] using congrFun ha j
      have nonpos := (orth S.K _ hp (ko a)).1
      simp [selfInter, inter, tail, sf] at nonpos
      intro j
      refine Fin.cases ?_ tail j
      nlinarith
    simpa using lind.fintype_card_le_finrank
  · intro k hk
    let S : GenTypeSurface 8 :=
      ⟨by decide, fun i => if i.val = 0 then 3 else 1,
        fun i => if i.val = 0 then 100 else i.val,
        by decide, char 8, by decide, by decide⟩
    let C : Fin 8 → NSVec 8 := fun i j =>
      if i.val = 7 then (if j.val = 0 ∨ 6 ≤ j.val then 1 else 0)
      else if j.val = i.val+1 then 1 else if j.val = i.val+2 then -1 else 0
    have ex : IsNegTwoConfig S C := by
      unfold IsNegTwoConfig IsSmoothRatCurve
      dsimp only [S,C]
      decide +kernel
    exact ⟨8,S,fun i => C (Fin.castLE hk i), fun i => ex.1 _,
      fun i j hij => ex.2 _ _ (fun he => hij (Fin.ext (congrArg (fun x : Fin 8 => x.val) he)))⟩
  · let S : GenTypeSurface 1 :=
      ⟨by decide, fun i => if i.val = 0 then 3 else 1, fun i => if i.val = 0 then 3 else 1,
        by decide, char 1, by decide, by decide⟩
    refine ⟨S, fun t i => if i.val = 0 then t else -(t : ℤ)-2, ?_⟩
    intro t
    simp [IsSmoothRatCurve, S, selfInter, inter, sumFin, Fin.last]
    repeat' constructor
    all_goals nlinarith
