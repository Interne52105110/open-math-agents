import OMAStatements.S_mo_265240
import Mathlib

/-!
Evaluate chains one simplex at a time. The alternating face sum on
functions squares to zero by separating the first vertex. Truncation
at vertices is handled by checking the lengths of the faces.
-/

open OMA.S_mo_265240 in
theorem OMA.solution : type_of% @OMA.S_mo_265240.main := by
  have app {V R : Type} [DecidableEq V] [CommRing R] (P Q : SimpChain V R) (t) :
      chainEval (P ++ Q) t = chainEval P t + chainEval Q t := by
    induction P with
    | nil => simp [chainEval]
    | cons a P ih =>
      obtain ⟨c,s⟩ := a
      simp only [List.cons_append, chainEval, ih, add_assoc]
  have ba {V R : Type} [CommRing R] (P Q : SimpChain V R) :
      chainBdry (P ++ Q) = chainBdry P ++ chainBdry Q := by
    induction P with
    | nil => rfl
    | cons a P ih =>
      obtain ⟨c,s⟩ := a
      simp only [List.cons_append, chainBdry, ih, List.append_assoc]
  have sign {R : Type} [CommRing R] (n) : (altSign (n+1) : R) = -altSign n := by
    unfold altSign
    by_cases h : n % 2 = 0
    · rw [if_neg (by omega : ¬ (n+1)%2 = 0), if_pos h]
    · rw [if_pos (by omega : (n+1)%2 = 0), if_neg h, neg_neg]
  have neg {V R : Type} [DecidableEq V] [CommRing R] (P : SimpChain V R) (t) :
      chainEval (chainNeg P) t = -chainEval P t := by
    induction P with
    | nil => simp [chainNeg, chainEval]
    | cons a P ih =>
      obtain ⟨c,s⟩ := a
      change chainEval ((-c,s) :: chainNeg P) t = _
      rw [chainEval, ih, chainEval]
      split <;> simp [add_comm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V R _ _ P t
    let D (f : List V → R) (s : List V) :=
      ∑ i ∈ Finset.range s.length, altSign i * f (removeAt i s)
    have recD (f : List V → R) (x : V) (s : List V) :
        D f (x::s) = f s - D (fun l => f (x::l)) s := by
      unfold D
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [removeAt, sign, neg_mul, Finset.sum_neg_distrib]
      simp [altSign, sub_eq_add_neg, add_comm]
    have dd (s : List V) (f : List V → R) : D (D f) s = 0 := by
      induction s generalizing f with
      | nil => simp [D]
      | cons x s ih =>
        rw [recD]
        have e : (fun l => D f (x::l)) = fun l => f l - D (fun r => f (x::r)) l :=
          funext fun l => recD f x l
        rw [e]
        have subD (g h : List V → R) :
            D (fun l => g l - h l) s = D g s - D h s := by
          simp only [D, mul_sub, Finset.sum_sub_distrib]
        rw [subD]
        exact sub_eq_zero.mpr (sub_eq_self.mpr (ih (fun r => f (x::r)))).symm
    let f : List V → R := fun s => if s = t then 1 else 0
    have single (c : R) (s : List V) :
        chainEval (simplexBdry c s) t = if s.length ≤ 1 then 0 else c * D f s := by
      have aux (n : ℕ) : chainEval (simplexBdryAux c s n) t =
          c * ∑ i ∈ Finset.range n, altSign i * f (removeAt i s) := by
        induction n with
        | zero => simp [simplexBdryAux, chainEval]
        | succ n ih =>
          rw [simplexBdryAux, chainEval, ih, Finset.sum_range_succ, mul_add]
          unfold f
          split <;> ring
      unfold simplexBdry
      split
      · rfl
      · exact aux _
    have len (s : List V) (i : ℕ) (hi : i < s.length) :
        (removeAt i s).length + 1 = s.length := by
      induction s generalizing i with
      | nil => simp at hi
      | cons x s ih =>
        cases i with
        | zero => rfl
        | succ i => exact congrArg Nat.succ (ih i (Nat.lt_of_succ_lt_succ hi))
    have twice (c : R) (s : List V) :
        chainEval (chainBdry (simplexBdry c s)) t = 0 := by
      unfold simplexBdry
      split
      · rfl
      · have aux (n : ℕ) (hn : n ≤ s.length) :
            chainEval (chainBdry (simplexBdryAux c s n)) t =
            if s.length ≤ 2 then 0 else
              c * ∑ i ∈ Finset.range n, altSign i * D f (removeAt i s) := by
          induction n with
          | zero => simp [simplexBdryAux, chainBdry, chainEval]
          | succ n ih =>
            rw [simplexBdryAux, chainBdry, app, single, ih (by omega)]
            have hl := len s n hn
            rw [Finset.sum_range_succ]
            split_ifs <;> try omega
            all_goals ring
        rw [aux _ le_rfl]
        change (if s.length ≤ 2 then 0 else c * D (D f) s) = 0
        simp [dd]
    induction P with
    | nil => rfl
    | cons a P ih =>
      obtain ⟨c,s⟩ := a
      rw [chainBdry, ba, app, twice, zero_add, ih]
  · rintro V R _ _ K ⟨p,hp,hn,hs,hc⟩ t
    let P := chainBdry (fundChain (R := R) K)
    have ev (Q : SimpChain V R) : chainEval Q t =
        ∑ i : Fin Q.length, if Q[i].2 = t then Q[i].1 else 0 := by
      induction Q with
      | nil => simp [chainEval]
      | cons a Q ih =>
        obtain ⟨c,s⟩ := a
        rw [chainEval, ih]
        exact (Fin.sum_univ_succ (fun i : Fin (Q.length+1) =>
          if ((c,s)::Q)[i].2 = t then ((c,s)::Q)[i].1 else 0)).symm
    change chainEval P t = 0
    rw [ev]
    refine Finset.sum_involution (fun i _ => p i) ?_ ?_ ?_ ?_
    · intro i _
      change (if P[i].2 = t then P[i].1 else 0) +
        (if P[p i].2 = t then P[p i].1 else 0) = 0
      have es : P[p i].2 = P[i].2 := hs i
      have ec : P[p i].1 = -P[i].1 := hc i
      rw [es, ec]
      split <;> simp
    · exact fun i _ _ => hn i
    · exact fun _ _ => Finset.mem_univ _
    · exact fun i _ => hp i
  · intro V R _ _ L h t
    have cone (x : V) (c : R) (s : List V) (n) :
        chainEval (simplexBdryAux c (x::s) (n+1)) t =
        (if s = t then c else 0) - chainEval (stellarSubdivAux x c s n) t := by
      induction n with
      | zero => simp [simplexBdryAux, removeAt, altSign, chainEval, stellarSubdivAux]
      | succ n ih =>
        rw [simplexBdryAux, chainEval, ih, stellarSubdivAux, chainEval, removeAt, sign]
        split_ifs <;> ring
    unfold chainSub
    rw [app, neg]
    induction L with
    | nil => simp [chainEval, chainStellarSubdiv, chainStellarCone, chainBdry]
    | cons a L ih =>
      obtain ⟨x,c,s⟩ := a
      have hl : 1 ≤ s.length := h (x,c,s) (by simp)
      specialize ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
      simp only [List.map_cons, chainEval, chainStellarSubdiv, app, chainStellarCone,
        chainBdry, simplexBdry, List.length_cons, if_neg (by omega : ¬ s.length + 1 ≤ 1),
        cone, stellarSubdiv]
      rw [← ih]
      ring
  · intro A n
    let _ := A.instC n
    let _ := A.instC (n+1)
    refine ⟨fun P => ⟨0, by rw [sub_self, A.d_zero]⟩, ?_, ?_⟩
    · rintro P Q ⟨C,h⟩
      exact ⟨-C, by rw [A.d_neg, ← h, neg_sub]⟩
    · rintro P Q S ⟨C,h⟩ ⟨D,k⟩
      exact ⟨C+D, by rw [A.d_add, ← h, ← k]; abel⟩
  · intro A B f g h n z hz he h0
    let _ := A.instC n
    let _ := B.instC (n+1)
    exact ⟨h (n+1) z, by rw [he, hz, h0, add_zero]⟩
  · intro V R _ _ r P Q C hp hq
    have scale (L : SimpChain V R) (t) :
        chainEval (chainScale r L) t = r * chainEval L t := by
      induction L with
      | nil => simp [chainScale, chainEval]
      | cons a L ih =>
        obtain ⟨c,s⟩ := a
        change chainEval ((r*c,s)::chainScale r L) t = _
        rw [chainEval, ih, chainEval, mul_add]
        split <;> simp
    have comm (L : SimpChain V R) : chainBdry (chainScale r L) = chainScale r (chainBdry L) := by
      induction L with
      | nil => rfl
      | cons a L ih =>
        obtain ⟨c,s⟩ := a
        have aux (n) : simplexBdryAux (r*c) s n = chainScale r (simplexBdryAux c s n) := by
          induction n with
          | zero => rfl
          | succ n ih =>
            rw [simplexBdryAux, ih, simplexBdryAux, mul_assoc]
            rfl
        change chainBdry ((r*c,s)::chainScale r L) = _
        rw [chainBdry, ih, chainBdry]
        simp only [simplexBdry]
        split
        · rfl
        · rw [aux]
          exact (List.map_append).symm
    constructor
    · intro t
      rw [comm, scale, hp, chainEval, mul_zero]
    · intro t
      specialize hq t
      unfold chainSub at hq ⊢
      rw [app, neg] at hq
      rw [app, neg, scale, scale, comm, scale, ← hq, mul_add, mul_neg]
  · intro m hm k h
    by_cases hk : k ≤ 0
    · nlinarith
    · have : 1 ≤ k := by omega
      nlinarith
