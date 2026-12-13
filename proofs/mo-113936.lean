import OMAStatements.S_mo_113936
import Mathlib

/-!
Pass to the subsequence indexed by multiples of N, using telescoping
for compatibility. Multiplication by X shifts coefficients. In the dual
numbers the image of X equals its kernel, ruling out a splitting.
-/

open OMA.S_mo_113936 in
theorem OMA.solution : type_of% @OMA.S_mo_113936.main := by
  have cancel {R : Type} (A : RingData R) (x y : R)
      (h : A.add x (A.neg y) = A.zero) : x = y := by
    calc
      x = A.add x A.zero := by rw [A.add_comm, A.zero_add]
      _ = y := by rw [← A.add_neg y, A.add_comm y, ← A.add_assoc, h, A.zero_add]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro R A F G N hn fg gf
    have tel {J : IdealFiltration A} (t : AdicTower A J) (n m : Nat) (h : n ≤ m) :
        J.mem n (A.add (t.seq m) (A.neg (t.seq n))) := by
      induction m, h using Nat.le_induction with
      | base => rw [A.add_neg]; exact J.mem_zero n
      | succ m hm ih =>
        have u := J.mem_add n _ _ (J.antitone n m _ hm (t.compat m)) ih
        rw [A.add_assoc, ← A.add_assoc (A.neg _), A.add_comm (A.neg _),
          A.add_neg, A.zero_add] at u
        exact u
    let f (t : AdicTower A F) : AdicTower A G :=
      ⟨t.seq, fun n => fg n _ (t.compat n)⟩
    let g (t : AdicTower A G) : AdicTower A F :=
      ⟨fun n => t.seq (N*n), fun n => gf n _ (tel t (N*n) (N*(n+1))
        (Nat.mul_le_mul_left N (Nat.le_succ n)))⟩
    have bound (n : Nat) : n ≤ N*n := by simpa using Nat.mul_le_mul_right n hn
    exact ⟨f, g, fun t n => tel t n _ (bound n), fun t n => tel t n _ (bound n)⟩
  · intro R A t n
    induction n with
    | zero => rfl
    | succ n ih => exact (cancel A _ _ (t.compat n)).trans ih
  · intro K A
    have zm (x : K) : A.mul A.zero x = A.zero := by
      have h := A.right_distrib A.zero A.zero x
      rw [A.zero_add] at h
      have e := congrArg (fun z => A.add z (A.neg (A.mul A.zero x))) h
      rw [A.add_assoc, A.add_neg, A.add_comm (A.mul _ _) A.zero, A.zero_add] at e
      exact e.symm
    have shift (f : FPS K) : fpsMul A (fpsX A) f = fpsShift A f := by
      funext n
      cases n with
      | zero => exact zm _
      | succ n =>
        have aux (m : Nat) :
            fpsSum A (m+1) (fun i => A.mul (fpsX A i) (f (n+1-i))) = f n := by
          induction m with
          | zero =>
            rw [fpsSum, fpsSum]
            change A.add (A.mul A.zero _) (A.mul A.one _) = _
            rw [zm, A.zero_add, A.one_mul, Nat.add_sub_cancel]
          | succ m ih =>
            rw [fpsSum, ih]
            change A.add (f n) (A.mul A.zero _) = _
            rw [zm, A.add_comm, A.zero_add]
        exact aux n
    refine ⟨shift, ?_, ?_, fun c => ⟨fun _ => c, rfl⟩⟩
    · intro f g h
      rw [shift, shift] at h
      funext n
      exact congrFun h (n+1)
    · intro f
      constructor
      · intro h
        refine ⟨fun n => f (n+1), ?_⟩
        refine (shift (fun n => f (n+1))).trans ?_
        funext n
        cases n with
        | zero => exact h.symm
        | succ n => rfl
      · rintro ⟨g, rfl⟩
        rw [shift]
        rfl
  · have imageX (a : F2Dual) : a.c0 = false ↔ ∃ b, f2DualMul f2DualX b = a := by
      constructor
      · intro h
        exact ⟨⟨a.c1, false⟩, by cases a; simp_all [f2DualMul, f2DualX]⟩
      · rintro ⟨b, rfl⟩
        rfl
    have ker (a : F2Dual) : f2DualMul f2DualX a = f2DualZero ↔ a.c0 = false := by
      rcases a with ⟨x,y⟩
      simp [f2DualMul, f2DualZero, f2DualX]
    refine ⟨rfl, fun a => (ker a).trans (imageX a), imageX,
      fun c => ⟨⟨c,false⟩, rfl⟩, fun _ => rfl, ?_⟩
    intro m s r hs hr ht
    have hi (i : Fin m) : ∃ b, f2DualMul f2DualX b = s true i := by
      apply (imageX _).mp
      apply (ker _).mp
      rw [hs]
      exact (hs f2DualZero true i).symm.trans (by rfl)
    choose v hv using hi
    have h := hr f2DualX v
    rw [funext hv, ht] at h
    contradiction
