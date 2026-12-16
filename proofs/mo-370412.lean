import OMAStatements.S_mo_370412
import Mathlib

/-!
Bound every coordinate by a common number. Composition takes two extra
levels, and recursion uses one level for iteration and one for doubling.
The recursor at function type generates the Ackermann rows.
-/

open OMA.S_mo_370412 in
theorem OMA.solution : type_of% @OMA.S_mo_370412.main := by
  have gt (m n : ℕ) : n < OMA.S_mo_370412.ack m n := by
    induction m generalizing n with
    | zero => simp [OMA.S_mo_370412.ack]
    | succ m ih =>
      induction n with
      | zero => rw [OMA.S_mo_370412.ack]; exact lt_trans Nat.zero_lt_one (ih 1)
      | succ n h => rw [OMA.S_mo_370412.ack]; exact lt_of_le_of_lt h (ih _)
  have inc (m : ℕ) : StrictMono (OMA.S_mo_370412.ack m) := by
    apply strictMono_nat_of_lt_succ
    intro n
    cases m with
    | zero => simp [OMA.S_mo_370412.ack]
    | succ m => rw [OMA.S_mo_370412.ack]; exact gt _ _
  have recEq (m n : ℕ) : OMA.S_mo_370412.ack (m+1) (n+1) = OMA.S_mo_370412.ack m (OMA.S_mo_370412.ack (m+1) n) := by rw [OMA.S_mo_370412.ack]
  have up (n : ℕ) : StrictMono (fun m => OMA.S_mo_370412.ack m n) := by
    apply strictMono_nat_of_lt_succ
    intro m
    change OMA.S_mo_370412.ack m n < OMA.S_mo_370412.ack (m+1) n
    induction n with
    | zero => rw [OMA.S_mo_370412.ack]; exact inc m Nat.zero_lt_one
    | succ n ih =>
      rw [recEq]
      exact inc m (lt_of_le_of_lt (gt m n) ih)
  have shift (m n : ℕ) : OMA.S_mo_370412.ack m (n+1) ≤ OMA.S_mo_370412.ack (m+1) n := by
    cases n with
    | zero => rw [OMA.S_mo_370412.ack]
    | succ n =>
      rw [recEq]
      exact (inc m).monotone (lt_of_le_of_lt (gt m n) (up n (Nat.lt_succ_self m)))
  have twice (n : ℕ) : 2*n+2 ≤ OMA.S_mo_370412.ack 2 n := by
    have one (k) : k+2 ≤ OMA.S_mo_370412.ack 1 k := by simpa only [OMA.S_mo_370412.ack] using shift 0 k
    induction n with
    | zero => rw [OMA.S_mo_370412.ack]; exact le_trans (by decide : 2 ≤ 1+2) (one 1)
    | succ n ih =>
      rw [OMA.S_mo_370412.ack]
      exact le_trans (by omega) (one (OMA.S_mo_370412.ack 2 n))
  have liftB (m n : ℕ) (hm : 2 ≤ m) : OMA.S_mo_370412.ack m (2*n) ≤ OMA.S_mo_370412.ack (m+1) n := by
    cases n with
    | zero => exact (up 0).monotone (Nat.le_succ m)
    | succ n =>
      rw [recEq m n]
      apply (inc m).monotone
      exact le_trans (by omega : 2*(n+1) ≤ 2*n+2) ((twice n).trans ((up n).monotone (by omega)))
  have cons {k x b} {v : Fin k → ℕ} (a : x ≤ b) (h : ∀ i, v i ≤ b) :
      ∀ i, consTuple x v i ≤ b := by
    rintro ⟨_|i,hi⟩
    · exact a
    · exact h ⟨i,by omega⟩
  have major (k) (f : (Fin k → ℕ) → ℕ) (h : OMA.S_mo_370412.PrimRec k f) :
      ∃ m, ∀ b v, (∀ i, v i ≤ b) → f v < OMA.S_mo_370412.ack m b := by
    induction h with
    | zero => exact ⟨0,fun b _ _ => by simp [OMA.S_mo_370412.ack]⟩
    | succ =>
      refine ⟨1,fun b v h => ?_⟩
      exact lt_of_le_of_lt (Nat.succ_le_succ (h _)) (by simpa only [OMA.S_mo_370412.ack] using (up b) (by decide : 0 < 1))
    | proj k i => exact ⟨0,fun b _ h => lt_of_le_of_lt (h i) (gt _ _)⟩
    | @comp k m g fs _ _ ig ih =>
      obtain ⟨a,ha⟩ := ig
      choose r hr using ih
      let l := a + Finset.univ.sup r
      refine ⟨l+2,fun b v hv => ?_⟩
      have sub (j) : fs j v ≤ OMA.S_mo_370412.ack (l+1) b := by
        apply le_trans (hr j b v hv).le
        apply (up b).monotone
        have := Finset.le_sup (f := r) (Finset.mem_univ j)
        unfold l
        omega
      apply lt_of_lt_of_le (ha _ _ sub)
      apply le_trans _ (shift (l+1) b)
      rw [recEq l b]
      exact (up _).monotone (Nat.le_add_right _ _)
    | @prec k f g _ _ ih ig =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨c,hc⟩ := ig
      let l := a+c+2
      refine ⟨l+2,fun b v hv => ?_⟩
      have ht (i : Fin k) : tailTuple v i ≤ b := hv _
      have aux (y : ℕ) : primRecAux f g (tailTuple v) y < OMA.S_mo_370412.ack (l+1) (b+y) := by
        induction y with
        | zero =>
          rw [primRecAux]
          exact lt_of_lt_of_le (ha b _ ht) ((up b).monotone (by unfold l; omega))
        | succ y ih =>
          rw [primRecAux, ← Nat.add_assoc, recEq l (b+y)]
          have t := gt (l+1) (b+y)
          exact lt_of_lt_of_le (hc _ _ (cons (by omega) (cons ih.le
            (fun i => (ht i).trans (by omega))))) ((up _).monotone (by unfold l; omega))
      apply lt_of_lt_of_le (aux _)
      apply le_trans _ (liftB (l+1) b (by unfold l; omega))
      exact (inc _).monotone (by have := hv ⟨0,by omega⟩; omega)
  have coord (k) (v : Fin k → ℕ) : ∀ i, v i ≤ sumTuple v := by
    induction k with
    | zero => exact fun i => Fin.elim0 i
    | succ k ih =>
      rw [sumTuple]
      rintro ⟨_|i,hi⟩
      · exact Nat.le_add_right _ _
      · exact le_trans (ih (tailTuple v) ⟨i,by omega⟩) (Nat.le_add_left _ _)
  clear gt inc shift up twice liftB cons recEq
  let add (Γ : List Ty) : Term Γ (.arr .nat (.arr .nat .nat)) :=
    .lam (.lam (.recT .nat (.var (.vs .vz)) (.lam (.lam (.succ (.var .vz)))) (.var .vz)))
  let mul (Γ : List Ty) : Term Γ (.arr .nat (.arr .nat .nat)) :=
    .lam (.lam (.recT .nat .zero (.lam (.lam (.app (.app (add _) (.var .vz))
      (.var (.vs (.vs (.vs .vz))))))) (.var .vz)))
  let pow : Term [] (.arr .nat (.arr .nat .nat)) :=
    .lam (.lam (.recT .nat (.succ .zero) (.lam (.lam (.app (.app (mul _) (.var .vz))
      (.var (.vs (.vs (.vs .vz))))))) (.var .vz)))
  have ea (Γ) (e : Env Γ) (x y : ℕ) : eval (add Γ) e x y = x+y := by
    change natRec x (fun _ z => z+1) y = _
    induction y with
    | zero => rfl
    | succ y ih => exact congrArg Nat.succ ih
  have em (Γ) (e : Env Γ) (x y : ℕ) : eval (mul Γ) e x y = x*y := by
    induction y with
    | zero => rfl
    | succ y ih =>
      change eval (add _) (.cons (a := .nat) (eval (mul Γ) e x y) (.cons (a := .nat) y (.cons (a := .nat) y.succ (.cons (a := .nat) x e))))
        (eval (mul Γ) e x y) x = _
      rw [ea,ih,Nat.mul_succ]
  let T (Γ : List Ty) : Term Γ (.arr .nat (.arr .nat .nat)) :=
    .lam (.recT (.arr .nat .nat) (.lam (.succ (.var .vz)))
      (.lam (.lam (.lam (.recT .nat (.app (.var (.vs .vz)) (.succ .zero))
        (.lam (.lam (.app (.var (.vs (.vs (.vs .vz)))) (.var .vz)))) (.var .vz)))))
      (.var .vz))
  have et (Γ) (e : Env Γ) (m n : ℕ) : eval (T Γ) e m n = OMA.S_mo_370412.ack m n := by
    change natRec (α := ℕ → ℕ) (fun i => i+1)
      (fun _ f k => natRec (f 1) (fun _ z => f z) k) m n = _
    induction m generalizing n with
    | zero => simp [OMA.S_mo_370412.ack,natRec]
    | succ m ih =>
      induction n with
      | zero => rw [OMA.S_mo_370412.ack]; exact ih 1
      | succ n h =>
        rw [OMA.S_mo_370412.ack, ← h]
        exact ih _
  let D : Term [] (.arr .nat .nat) := .lam (.app (.app (T _) (.var .vz)) (.var .vz))
  have df : InFragment 1 D := by simp [D,T,InFragment,tyRank]
  refine ⟨⟨?_,?_,?_⟩,⟨⟨add [],?_,ea _ .nil⟩,⟨mul [],?_,em _ .nil⟩,⟨pow,?_,?_⟩⟩,
    ⟨⟨T [],?_,et _ .nil⟩,⟨D,df,fun n => et _ (.cons (a := .nat) n .nil) n n⟩⟩,?_,⟨D,df,?_⟩⟩
  · intro ctx a n m t h le
    induction t <;> simp only [InFragment] at * <;> grind
  · intros; rfl
  · intros; exact ⟨rfl,rfl⟩
  · simp [add,InFragment,tyRank]
  · simp [mul,add,InFragment,tyRank]
  · simp [pow,mul,add,InFragment,tyRank]
  · intro x y
    induction y with
    | zero => rfl
    | succ y ih =>
      change eval (mul _) (.cons (a := .nat) (eval pow .nil x y) (.cons (a := .nat) y (.cons (a := .nat) y.succ (.cons (a := .nat) x .nil))))
        (eval pow .nil x y) x = _
      rw [em,ih,pow_succ]
  · simp [T,InFragment,tyRank]
  · intro k f h
    obtain ⟨m,hm⟩ := major k f h
    exact ⟨m,fun v => hm _ _ (coord k v)⟩
  · intro h
    obtain ⟨m,hm⟩ := major _ _ h
    exact (hm m (fun _ => m) (fun _ => le_rfl)).ne (et _ (.cons (a := .nat) m .nil) m m)
