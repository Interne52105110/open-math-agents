import OMAStatements.S_mo_463421
import Mathlib

/-!
Sign reversal cancels successive mutation corrections. Rotation shifts
the list of cuts by one, and the final cut returns to the original word.
Testing the Frobenius pairing on the six basis elements recovers all coordinates.
-/

open OMA.S_mo_463421 in
theorem OMA.solution : type_of% @OMA.S_mo_463421.main := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · have neg (a b : Int) : fzDelta (-a) (-b) = -fzDelta a b := by
      unfold fzDelta
      split_ifs <;> simp_all
      all_goals omega
    have swap (a b : Int) : fzDelta a b = fzDelta b a := by
      simp [fzDelta, and_comm, mul_comm]
    have z (a : Int) : fzDelta a 0 = 0 := by simp [fzDelta]
    have z' (a : Int) : fzDelta 0 a = 0 := (swap _ _).trans (z a)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n k B h
      constructor
      · intro i
        rw [mutate, h.1, h.2 i k]
        simp [fzDelta]
        split_ifs <;> omega
      · intro i j
        rw [mutate, mutate, h.2 i j, h.2 k j, h.2 i k, neg, swap (B k j)]
        split_ifs <;> omega
    · intro n k B _
      funext i j
      simp [mutate, neg]
      split <;> omega
    · intro n k l B h hkl
      by_cases e : k = l
      · rw [e]
      have hlk : B l k = 0 := by rw [h.2 k l, hkl, neg_zero]
      funext i j
      by_cases ik : i = k <;> by_cases il : i = l <;>
        by_cases jk : j = k <;> by_cases jl : j = l <;>
        simp_all [mutate, Ne.symm e]
      all_goals omega
    · unfold IsSkewSymm
      exact ⟨by decide, by decide, by funext i j; revert i j; decide⟩
  · have fold (Q : Quiver) (e : Q.E) (p : List Q.E) (W : Potential Q) (a : Int) :
        W.foldl (fun s t => s + t.1 * cycleDeriv Q e t.2 p) a =
        a + (W.map (fun t => t.1 * cycleDeriv Q e t.2 p)).sum := by
      induction W generalizing a with
      | nil => simp
      | cons t W ih => simp [ih, add_assoc]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro Q e c p
      let _ : DecidableEq Q.E := Q.decE
      let F := fun i => match rotateN i c with
        | a :: rest => decide (a = e ∧ rest = p)
        | [] => false
      have rot (n : Nat) (l : List Q.E) : rotateN n l = l.rotate n := by
        induction n generalizing l with
        | zero => simp [rotateN]
        | succ n ih => cases l <;> simp [rotateN, rotate1, ih]
      have last : F c.length = F 0 := by simp [F, rot]
      have shift (n : Nat) :
          ((List.range n).filter (fun i => F (i+1))).length + (F 0).toNat =
          ((List.range n).filter F).length + (F n).toNat := by
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [List.range_succ, List.filter_append, List.filter_append,
            List.length_append, List.length_append]
          cases h : F n <;> cases g : F (n+1) <;> simp [h,g] at ih ⊢ <;> omega
      have len : (rotate1 c).length = c.length := by cases c <;> simp [rotate1]
      unfold cycleDeriv
      rw [len]
      have hs := shift c.length
      rw [last] at hs
      exact congrArg Int.ofNat (Nat.add_right_cancel hs)
    · intros
      simp [cyclicDeriv, fold]
    · intro Q e k W p
      simp [cyclicDeriv, fold, Function.comp_def, List.sum_map_mul_left, mul_assoc]
    · intro Q a b c ab bc ac
      have r : List.range 3 = [0,1,2] := rfl
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> intros <;>
        simp_all [cycleDeriv, rotateN, rotate1, ne_comm]
  · intro K
    have az (x) : K.add x K.zero = x := (K.add_comm _ _).trans (K.zero_add _)
    have mo (x) : K.mul x K.one = x := (K.mul_comm _ _).trans (K.one_mul _)
    have mz (x) : K.mul x K.zero = K.zero := by
      have h := K.left_distrib x K.zero K.zero
      rw [K.zero_add] at h
      exact calc
        _ = K.add (K.mul x K.zero) (K.add (K.mul x K.zero) (K.neg (K.mul x K.zero))) := by
          rw [K.add_neg, az]
        _ = K.zero := by rw [← K.add_assoc, ← h, K.add_neg]
    have zm (x) : K.mul K.zero x = K.zero := (K.mul_comm _ _).trans (mz _)
    have rd (x y z) : K.mul (K.add x y) z = K.add (K.mul x z) (K.mul y z) := by
      rw [K.mul_comm, K.left_distrib, K.mul_comm z x, K.mul_comm z y]
    have lc (x y z) : K.add x (K.add y z) = K.add y (K.add x z) := by
      rw [← K.add_assoc, K.add_comm x y, K.add_assoc]
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ _ => rfl, fun _ => rfl, ?_, ?_⟩
    · intros
      simp [algMul, K.mul_assoc, K.add_assoc, K.left_distrib, rd]
    · intro x
      simp [algMul, algOne, K.one_mul, mo, zm, mz, az, K.zero_add]
    · simp [algAdd, algE0, algE1, algE2, algOne, az, K.zero_add]
    · simp [algMul, algA, algB, algC, algZero, zm, mz, K.zero_add]
    · intros
      simp [frobForm, algMul, nakayama, K.mul_comm, K.add_assoc, K.add_comm, lc]
    all_goals
      rintro ⟨a,b,c,d,e,f⟩ h
      have h0 := h (algE0 K)
      have h1 := h (algE1 K)
      have h2 := h (algE2 K)
      have ha := h (algA K)
      have hb := h (algB K)
      have hc := h (algC K)
      simp [frobForm, algMul, algE0, algE1, algE2, algA, algB, algC,
        K.one_mul, mo, zm, mz, az, K.zero_add] at h0 h1 h2 ha hb hc
      simp [h0,h1,h2,ha,hb,hc,algZero]
