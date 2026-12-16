import OMAStatements.S_mo_422515
import Mathlib

/-!
Full induction makes the numeral map surjective. Successor cancellation makes it injective.
Pull back predicate assignments and transport satisfaction by structural induction.
-/

open OMA.S_mo_422515 in
theorem OMA.solution : type_of% @OMA.S_mo_422515.main := by
  intro p n
  constructor
  · intro h
    have hn : numeral standard n = n := by
      clear h
      induction n with
      | zero => rfl
      | succ k ih => rw [numeral, ih]; rfl
    have hp : Peano standard := by
      exact ⟨fun _ _ e => Nat.succ.inj e, Nat.succ_ne_zero, Nat.add_zero, Nat.add_succ,
        Nat.mul_zero, Nat.mul_succ, fun P h0 hs k => Nat.rec h0 hs k⟩
    simpa only [hn] using h ℕ standard hp
  intro h D M hm
  obtain ⟨hi,hz,ha,has,hm0,hms,ind⟩ := hm
  have inj : Function.Injective (numeral M) := by
    intro i
    induction i with
    | zero =>
      rintro (_|j) e
      · rfl
      · exact (hz _ e.symm).elim
    | succ i ih =>
      rintro (_|j) e
      · exact (hz _ e).elim
      · exact congrArg Nat.succ (ih (hi e))
  have sur : Function.Surjective (numeral M) := by
    apply ind (fun a => ∃ k, numeral M k = a) ⟨0,rfl⟩
    rintro _ ⟨k,rfl⟩
    exact ⟨k+1,rfl⟩
  have add (i j : ℕ) : M.add (numeral M i) (numeral M j) = numeral M (i+j) := by
    induction j with
    | zero => exact ha _
    | succ j ih => rw [numeral,has,ih,Nat.add_succ,numeral]
  have mul (i j : ℕ) : M.mul (numeral M i) (numeral M j) = numeral M (i*j) := by
    induction j with
    | zero => exact hm0 _
    | succ j ih => rw [numeral,hms,ih,add,Nat.mul_succ]
  have tr (q : Formula) (x : ℕ → ℕ) (X : ℕ → D → Prop) :
      holds M q (fun i => numeral M (x i)) X ↔
      holds standard q x (fun j k => X j (numeral M k)) := by
    induction q generalizing x X with
    | falsum | mem => rfl
    | eq => exact inj.eq_iff
    | zero i => exact inj.eq_iff (a := x i) (b := 0)
    | succ i j => exact inj.eq_iff (a := (x i).succ) (b := x j)
    | add i j k => rw [holds,add]; exact inj.eq_iff
    | mul i j k => rw [holds,mul]; exact inj.eq_iff
    | imp p q ip iq => rw [holds,holds,ip,iq]
    | allNum i q ih =>
      rw [holds,holds,sur.forall]
      apply forall_congr'
      intro a
      have e : Function.update (fun j => numeral M (x j)) i (numeral M a) =
          fun j => numeral M (Function.update x i a j) := by
        funext j
        by_cases hj : j = i <;> simp [hj]
      rw [e,ih]
    | allSet i q ih =>
      have sp : Function.Surjective (fun P : D → Prop => fun k => P (numeral M k)) := by
        intro P
        exact ⟨fun d => P (Function.invFun (numeral M) d),
          funext fun k => congrArg P (Function.leftInverse_invFun inj k)⟩
      rw [holds,holds,sp.forall]
      apply forall_congr'
      intro P
      rw [ih]
      have e : (fun j k => Function.update X i P j (numeral M k)) =
          Function.update (fun j k => X j (numeral M k)) i (fun k => P (numeral M k)) := by
        funext j k
        by_cases hj : j = i <;> simp [hj]
      rw [e]
  exact (tr p (fun _ => n) (fun _ _ => False)).mpr h
