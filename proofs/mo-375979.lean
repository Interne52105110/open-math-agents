import OMAStatements.S_mo_375979
import Mathlib

/-!
Use torsion freeness on skew symmetry and Jacobi. Compute the sphere sums
by induction and construct both brackets on the additive group of triples.
-/

open OMA.S_mo_375979 in
theorem OMA.solution : type_of% @OMA.S_mo_375979.main := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro L G p x hx
    have even (q : ℕ) (y : L) (hy : G.homog q y) (hq : q % 2 = 0) :
        G.bracket y y = G.zero := by
      have e := G.skew_symm q q y y hy hy
      have hn : (q*q+1)%2 ≠ 0 := by simp [Nat.add_mod, Nat.mul_mod, hq]
      simp only [signAct, if_neg hn] at e
      apply G.two_torsion_free
      exact (congrArg (fun z => G.add z (G.bracket y y)) e).trans (G.add_left_neg _)
    refine ⟨even p x hx, fun hp => ?_⟩
    have j := G.jacobi p p p x x x hx hx hx
    have hn : p*p%2 ≠ 0 := by simp [Nat.mul_mod, hp]
    simp only [signAct, if_neg hn] at j
    have n := G.three_torsion_free _ j
    have a := G.add_left_neg (G.bracket x (G.bracket x x))
    rw [n, G.zero_add] at a
    have b := G.homog_bracket p p x x hx hx
    refine ⟨a, ?_, even _ _ b (by omega)⟩
    rw [G.skew_symm _ _ _ _ b hx, a, signAct, G.neg_zero, ite_self]
  · intro e f o p
    have s : sumNat (o ++ p) = sumNat o + sumNat p := by
      induction o <;> simp_all [sumNat, add_assoc]
    have t : sumPred (e ++ f) = sumPred e + sumPred f := by
      induction e <;> simp_all [sumPred, add_assoc]
    simp only [homotopyEuler, List.length_append, formalDim, s, t]
    omega
  · intro k hk
    simp [homotopyEuler, formalDim, sumNat, sumPred]
    omega
  · intro e o he h
    simp [formalDim, sumNat, sumPred] at h
    omega
  · rintro b n d ⟨hn,h0,h1,h⟩ hd
    have aux (k : ℕ) (hk : k < n) : altBetti b (k+1) = 1 := by
      induction k with
      | zero => simp [altBetti, h0]
      | succ k ih => rw [altBetti, ih (by omega), h _ (by omega) (by omega)]; simp
    induction d, hd using Nat.le_induction with
    | base =>
      have e := aux (n-1) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at e
      rw [altBetti, e, h1]
      split <;> decide
    | succ k hk ih =>
      rw [altBetti, ih, h _ (by omega) (by omega)]
      simp
  · rintro p q b c n m ⟨hn,pn,pl⟩ ⟨hm,qm,ql⟩ eq ⟨_,b0,bn,bl⟩ ⟨_,c0,cm,cl⟩
    have e : n = m := by
      rcases lt_trichotomy n m with a|a|a
      · exact (pn ((eq n).trans (ql n hn a))).elim
      · exact a
      · exact (qm ((eq m).symm.trans (pl m hm a))).elim
    subst m
    refine ⟨rfl, fun k => ?_⟩
    by_cases h : k = 0
    · rw [h,b0,c0]
    by_cases g : k = n
    · rw [g,bn,cm]
    rw [bl k h g,cl k h g]
  · intro d
    let make (b : Vec3 → Vec3 → Vec3)
        (hl : ∀ y, b 0 y = 0) (hr : ∀ x, b x 0 = 0)
        (hb : ∀ p q x y, vec3Homog d p x → vec3Homog d q y →
          vec3Homog d (p+q) (b x y))
        (hs : ∀ p q x y, vec3Homog d p x → vec3Homog d q y →
          b x y = signAct Neg.neg (p*q+1) (b y x))
        (hj : ∀ x y z, b x (b y z) = 0) : GradedLie Vec3 :=
      { zero := 0, add := (· + ·), neg := Neg.neg, bracket := b, homog := vec3Homog d
        add_assoc := add_assoc, add_comm := add_comm, zero_add := zero_add
        add_left_neg := neg_add_cancel, neg_zero := neg_zero, neg_add := fun x y => by abel
        bracket_zero_left := hl, bracket_zero_right := hr
        homog_zero := fun _ => Or.inl rfl, homog_bracket := hb, skew_symm := hs
        jacobi := by intros; simp [hj, signAct]
        two_torsion_free := by rintro ⟨x,y,z⟩ h; simp [Prod.mk_add_mk] at h ⊢; omega
        three_torsion_free := by rintro ⟨x,y,z⟩ h; simp [Prod.mk_add_mk] at h ⊢; omega }
    have sign0 (k : ℕ) : signAct Neg.neg k (0 : Vec3) = 0 := by simp [signAct]
    have cen (x y : Vec3) (a : x.1 = 0) (b : x.2.1 = 0) :
        heisenbergBracket d x y = 0 ∧ heisenbergBracket d y x = 0 := by
      simp [heisenbergBracket,a,b]
    have hl := fun y => (cen 0 y rfl rfl).1
    have hr := fun x => (cen 0 x rfl rfl).2
    have hj (x y z : Vec3) : heisenbergBracket d x (heisenbergBracket d y z) = 0 := by
      apply (cen _ x ?_ ?_).2 <;> unfold heisenbergBracket <;> split <;> rfl
    have both (p q : ℕ) (x y : Vec3) (hx : vec3Homog d p x) (hy : vec3Homog d q y) :
        vec3Homog d (p+q) (heisenbergBracket d x y) ∧
        heisenbergBracket d x y = signAct Neg.neg (p*q+1) (heisenbergBracket d y x) := by
      rcases hx with rfl|⟨hp,_⟩|⟨_,a,b⟩
      · exact ⟨Or.inl (hl _), by change heisenbergBracket d 0 y = signAct _ _ (heisenbergBracket d y 0); rw [hl,hr,sign0]⟩
      · subst p
        rcases hy with rfl|⟨hq,_⟩|⟨_,a,b⟩
        · exact ⟨Or.inl (hr _), by change heisenbergBracket _ x 0 = signAct _ _ (heisenbergBracket _ 0 x); rw [hr,hl,sign0]⟩
        · subst q
          constructor
          · right; right
            refine ⟨by omega, ?_⟩
            unfold heisenbergBracket
            split <;> exact ⟨rfl,rfl⟩
          · rcases Nat.mod_two_eq_zero_or_one d with h|h <;>
              simp [heisenbergBracket, signAct, Nat.add_mod, Nat.mul_mod, h] <;> ring
        · exact ⟨Or.inl (cen y x a b).2, by rw [(cen y x a b).1,(cen y x a b).2,sign0]⟩
      · exact ⟨Or.inl (cen x y a b).1, by rw [(cen x y a b).1,(cen x y a b).2,sign0]⟩
    constructor
    · exact ⟨make abelianBracket (fun _ => rfl) (fun _ => rfl)
        (fun _ _ _ _ _ _ => Or.inl rfl) (fun _ _ _ _ _ _ => (sign0 _).symm)
        (fun _ _ _ => rfl), make (heisenbergBracket d) hl hr
        (fun p q x y a b => (both p q x y a b).1)
        (fun p q x y a b => (both p q x y a b).2) hj, rfl,rfl,rfl,rfl,rfl,rfl⟩
    · rintro ⟨f,s,h,e⟩
      obtain ⟨x,hx⟩ := s (1,0,0)
      obtain ⟨y,hy⟩ := s (0,1,0)
      have t := e x y
      simp [abelianBracket,h,hx,hy,heisenbergBracket] at t
