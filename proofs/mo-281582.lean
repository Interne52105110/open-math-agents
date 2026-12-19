import OMAStatements.S_mo_281582
import Mathlib

/-!
Use the sum of coordinates as fuel. Inductively every sufficient fuel level obeys every reset rule, since distinct resets commute.
-/

open OMA.S_mo_281582 in
theorem OMA.solution : type_of% @OMA.S_mo_281582.main := by
  classical
  intro d k hk V _ T comm nodes _ h
  let wt (a : Grid d k) := ∑ i, (a i).val
  have dec (a : Grid d k) (i) (hi : a i = top k) : wt (reset a i) < wt a := by
    apply Finset.sum_lt_sum
    · intro j _
      by_cases hj : j = i
      · simp [reset,hj]
      · simp [reset,hj]
    · exact ⟨i,Finset.mem_univ _,by simp [reset,hi,top,hk]⟩
  let base (a : Grid d k) := ∀ i, a i ≠ top k
  have get (a : Grid d k) (ha : ¬ base a) : ∃ i, a i = top k := by
    unfold base at ha
    push Not at ha
    exact ha
  let step (g : Grid d k → V) (a : Grid d k) :=
    if ha : base a then h ⟨a,ha⟩ else
      T (get a ha).choose a (g (reset a (get a ha).choose))
  let F : ℕ → Grid d k → V := Nat.rec (fun _ => Classical.arbitrary V) (fun _ g => step g)
  have succ (n a) : F (n+1) a = step (F n) a := rfl
  have rule (n : ℕ) (a : Grid d k) (ha : wt a ≤ n) (i) (hi : a i = top k) :
      F (n+1) a = T i a (F n (reset a i)) := by
    induction n generalizing a i with
    | zero => have := dec a i hi; omega
    | succ n ih =>
      have hn : ¬ base a := fun e => e i hi
      rw [succ (n+1) a]
      unfold step
      rw [dif_neg hn]
      let j := (get a hn).choose
      have hj : a j = top k := (get a hn).choose_spec
      change T j a (F (n+1) (reset a j)) = _
      by_cases e : j = i
      · rw [e]
      have h1 := dec a i hi
      have h2 := dec a j hj
      have eq : reset (reset a i) j = reset (reset a j) i := by
        funext x
        simp only [reset]
        split_ifs <;> grind
      rw [ih _ (by omega : wt (reset a j) ≤ n) i (by simp [reset,Ne.symm e,hi]),
        ih _ (by omega : wt (reset a i) ≤ n) j (by simp [reset,e,hj]),eq,comm j i a e hj hi]
  have stable (a : Grid d k) (n : ℕ) (hn : wt a ≤ n) :
      F (n+1) a = F (wt a+1) a := by
    induction n using Nat.strong_induction_on generalizing a with
    | h n ih =>
      by_cases ha : base a
      · simp only [succ,step,dif_pos ha]
      · obtain ⟨i,hi⟩ := get a ha
        have hd := dec a i hi
        rw [rule _ _ hn i hi,rule _ _ le_rfl i hi]
        have aux (m : ℕ) (hm : wt (reset a i) < m) (hm' : m ≤ n) :
            F m (reset a i) = F (wt (reset a i)+1) (reset a i) := by
          cases m with
          | zero => omega
          | succ t => exact ih t (by omega) _ (by omega)
        rw [aux n (by omega) le_rfl,aux (wt a) hd hn]
  let f (a : Grid d k) := F (wt a+1) a
  have hf (i : Fin d) (a : Grid d k) (hi : a i = top k) : f a = T i a (f (reset a i)) := by
    have hd := dec a i hi
    unfold f
    rw [← stable a (wt a+1) (by omega),rule (wt a+1) a (by omega) i hi,stable (reset a i) (wt a) hd.le]
  have hb (a) (ha : base a) : f a = h ⟨a,ha⟩ := by simp [f,succ,step,ha]
  refine ⟨f,hf,hb,?_⟩
  intro g hg gb
  funext a
  suffices ∀ n a, wt a ≤ n → g a = f a from this _ a le_rfl
  intro n
  induction n with
  | zero =>
    intro x hx
    have he : base x := by intro i hi; have := dec x i hi; omega
    exact (gb x he).trans (hb x he).symm
  | succ n ih =>
    intro x hx
    by_cases he : base x
    · exact (gb x he).trans (hb x he).symm
    obtain ⟨i,hi⟩ := get x he
    have := dec x i hi
    rw [hg i x hi,hf i x hi,ih _ (by omega)]
