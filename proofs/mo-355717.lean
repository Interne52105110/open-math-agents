import OMAStatements.S_mo_355717
import Mathlib

/-!
Represent the Gaussian sums in the complex numbers. Splitting on
the leading bit proves the product rule by induction on the prefix.
-/

open OMA.S_mo_355717 in
theorem OMA.solution : type_of% @OMA.S_mo_355717.main := by
  let C : GaussInt → ℂ := fun z => z.re + z.im * Complex.I
  have inj : Function.Injective C := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    simp [C] at hr hi
    rw [hr,hi]
  have add (x y : GaussInt) : C (GaussInt.add x y) = C x + C y := by
    simp [C,GaussInt.add]
    ring
  have mul (x y : GaussInt) : C (GaussInt.mul x y) = C x * C y := by
    simp [C,GaussInt.mul]
    linear_combination -(x.im : ℂ) * y.im * Complex.I_sq
  have phase (k : ℕ) : C (GaussInt.powI k) = Complex.I ^ (k%4) := by
    unfold GaussInt.powI
    generalize h : k%4 = r
    have : r < 4 := by omega
    interval_cases r <;> norm_num [C,show Complex.I ^ 3 = -Complex.I by rw [pow_succ,Complex.I_sq,neg_one_mul]]
  let S := fun (n : ℕ) (q : List Bool → ℕ) =>
    ((allBits n).map (fun v => Complex.I ^ (q v % 4))).sum
  have conv (n : ℕ) (q : List Bool → ℕ) : C (gaussSum n q) = S n q := by
    have aux (l : List (List Bool)) (a : GaussInt) :
        C (l.foldl (fun x v => GaussInt.add x (GaussInt.powI (q v))) a) =
        C a + (l.map (fun v => Complex.I ^ (q v % 4))).sum := by
      induction l generalizing a with
      | nil => simp
      | cons v l ih => simp only [List.foldl_cons,ih,add,phase,List.map_cons,List.sum_cons,add_assoc]
    unfold OMA.S_mo_355717.gaussSum
    rw [aux]
    simp [C,GaussInt.zero,S]
  have step (n : ℕ) (q : List Bool → ℕ) :
      S (n+1) q = S n (fun v => q (false::v)) + S n (fun v => q (true::v)) := by
    simp [S,allBits,Function.comp_def]
  have prod (n m : ℕ) (q r : List Bool → ℕ) :
      gaussSum (n+m) (sumQuad n q r) = GaussInt.mul (gaussSum n q) (gaussSum m r) := by
    apply inj
    rw [mul,conv,conv,conv]
    induction n generalizing q with
    | zero =>
      have per (a : ℕ) : Complex.I ^ (a%4) = Complex.I ^ a := by
        have h : Complex.I ^ 4 = 1 := by rw [show 4 = 2*2 by rfl,pow_mul,Complex.I_sq]; norm_num
        conv => rhs; rw [← Nat.mod_add_div a 4,pow_add,pow_mul,h,one_pow,mul_one]
      simp only [S,sumQuad,allBits,Nat.zero_add,List.take_zero,List.drop_zero,
        List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,per,pow_add]
      induction allBits m with
      | nil => simp
      | cons a l ih => simp only [List.map_cons,List.sum_cons,mul_add,ih]
    | succ n ih =>
      rw [Nat.succ_add,step,step n q,add_mul,← ih,← ih]
      rfl
  have pw (k : ℕ) : gaussSum k (qRP2Sum k) = GaussInt.pow ⟨1,1⟩ k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [qRP2Sum, show k+1 = 1+k by omega,prod,ih,add_comm 1 k]
      rfl
  have two {x : List Bool} (h : x.length = 2) : ∃ a b, x = [a,b] := by
    match x with
    | [] => contradiction
    | [_] => simp at h
    | a::b::l =>
      simp at h
      subst l
      exact ⟨a,b,rfl⟩
  refine ⟨?_,?_,?_,prod,⟨?_,?_,rfl,rfl⟩,⟨pw,?_,?_,?_,?_,?_⟩,rfl,?_,?_,rfl,rfl⟩
  · intro G A _ _ w h a x
    have z := a 0 0
    rw [zero_add] at z
    rw [← a,h]
    exact (add_left_cancel (show w 0 + w 0 = w 0 + 0 by rw [add_zero]; exact z.symm))
  · intro G _ w h a x
    have z := a 0 0
    have t := a x x
    rw [zero_add] at z
    rw [h] at t
    omega
  · intro n B q h x hx
    have e : xorBits x x = zeroBits n := by
      subst n
      clear h
      induction x with
      | nil => rfl
      | cons a l ih =>
        unfold xorBits zeroBits at *
        simp [List.replicate_succ]
    have t := h.2 x x hx hx
    rw [e,h.1] at t
    split_ifs at * <;> omega
  · refine ⟨rfl, ?_⟩
    intro x y hx hy
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hx
    obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp hy
    cases a <;> cases c <;> rfl
  · refine ⟨rfl, ?_⟩
    intro x y hx hy
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hx
    obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp hy
    cases a <;> cases c <;> rfl
  · rw [pw]; rfl
  · rw [pw]; rfl
  · rw [pw]; rfl
  · rw [pw]; unfold GaussInt.isPosReal; decide
  · intro k hk hl; rw [pw]; unfold GaussInt.isPosReal; interval_cases k <;> decide
  · refine ⟨rfl, ?_⟩
    intro x y hx hy
    obtain ⟨a,b,rfl⟩ := two hx
    obtain ⟨c,d,rfl⟩ := two hy
    cases a <;> cases b <;> cases d <;> cases c <;> rfl
  · refine ⟨rfl, ?_⟩
    intro x y hx hy
    obtain ⟨a,b,rfl⟩ := two hx
    obtain ⟨c,d,rfl⟩ := two hy
    cases a <;> cases b <;> cases d <;> cases c <;> rfl
