import OMAStatements.S_mo_187277
import Mathlib

/-!
Evaluate the coefficient identity at minus one over the combined support.
Odd squares determine the sign for twist knots. Each match in an
increasing interval strictly decreases the bound on the next index.
-/

open OMA.S_mo_187277 in
theorem OMA.solution : type_of% @OMA.S_mo_187277.main := by
  have ev (p : LPoly) (s : Finset ℤ) (hs : ∀ t ∈ p, t.2 ∈ s) :
      evalNeg1 p = ∑ k ∈ s, coeff p k * signPow k := by
    induction p with
    | nil => simp [evalNeg1, coeff]
    | cons t p ih =>
      obtain ⟨c,e⟩ := t
      simp only [List.mem_cons, forall_eq_or_imp] at hs
      rw [evalNeg1, ih hs.2]
      simp [coeff, add_mul, Finset.sum_add_distrib, hs.1]
  have congrEv (p q : LPoly) (h : lEq p q) : evalNeg1 p = evalNeg1 q := by
    let s := ((p ++ q).map Prod.snd).toFinset
    rw [ev p s (fun t ht => List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨t,List.mem_append_left _ ht,rfl⟩)), ev q s (fun t ht => List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨t,List.mem_append_right _ ht,rfl⟩))]
    unfold lEq at h
    simp only [h]
  have sign (x y : ℤ) : signPow (x+y) = signPow x * signPow y := by
    unfold signPow
    split_ifs <;> omega
  have app (p q : LPoly) : evalNeg1 (p ++ q) = evalNeg1 p + evalNeg1 q := by
    induction p with
    | nil => simp [evalNeg1]
    | cons t p ih => cases t; simp [evalNeg1, ih, add_assoc]
  have scale (c e : ℤ) (q : LPoly) :
      evalNeg1 (q.map (fun x => (c*x.1,e+x.2))) = c * signPow e * evalNeg1 q := by
    induction q with
    | nil => simp [evalNeg1]
    | cons t q ih => cases t; simp only [List.map_cons, evalNeg1, sign, ih]; ring
  have mul (p q : LPoly) : evalNeg1 (lMul p q) = evalNeg1 p * evalNeg1 q := by
    induction p with
    | nil => simp [lMul, evalNeg1]
    | cons t p ih => cases t; rw [lMul, app, scale, ih, evalNeg1, add_mul]
  have inv (p : LPoly) : evalNeg1 (lInv p) = evalNeg1 p := by
    have neg (e : ℤ) : signPow (-e) = signPow e := by unfold signPow; split_ifs <;> omega
    unfold lInv
    induction p with
    | nil => rfl
    | cons t p ih => cases t; simp only [List.map_cons, evalNeg1, neg, ih]
  have shift (p : LPoly) (k : ℤ) : evalNeg1 (lShift k p) = signPow k * evalNeg1 p := by
    simpa [lShift, add_comm k] using scale 1 k p
  have neg (p : LPoly) : evalNeg1 (lNeg p) = -evalNeg1 p := by
    simpa [lNeg, signPow] using scale (-1) 0 p
  have square (p : LPoly) (h : isFoxMilnor p) :
      ∃ s : ℤ, evalNeg1 p = s*s ∨ evalNeg1 p = -(s*s) := by
    obtain ⟨f,k,h⟩ := h
    refine ⟨evalNeg1 f, ?_⟩
    rcases h with h | h
    · rw [congrEv _ _ h, shift, mul, inv]
      unfold signPow
      split <;> simp
    · rw [congrEv _ _ h, neg, shift, mul, inv]
      unfold signPow
      split <;> simp
  have odd (p : LPoly) : evalNeg1 p % 2 = eval1 p % 2 := by
    induction p with
    | nil => rfl
    | cons t p ih =>
      cases t
      rw [evalNeg1, eval1]
      unfold signPow
      split <;> simp only [mul_one, mul_neg] <;> omega
  have mod8 (x : ℤ) (h : x%2 ≠ 0) : (x*x)%8 = 1 := by
    rw [Int.mul_emod]
    have : x%8 = 1 ∨ x%8 = 3 ∨ x%8 = 5 ∨ x%8 = 7 := by omega
    rcases this with e|e|e|e <;> rw [e] <;> decide
  have normal (p : LPoly) (hp : eval1 p = 1 ∨ eval1 p = -1) (h : isFoxMilnor p) :
      ∃ s : ℤ, (evalNeg1 p = s*s ∨ evalNeg1 p = -(s*s)) ∧ (s*s)%8 = 1 := by
    obtain ⟨s,e⟩ := square p h
    refine ⟨s,e,mod8 s ?_⟩
    intro he
    have : (s*s)%2 = 0 := by rw [Int.mul_emod, he]; decide
    have := odd p
    omega
  have twist (a : ℤ) : isFoxMilnor (twistAlex a) ↔ ∃ m : ℕ, a = -((m : ℤ)*(m+1)) := by
    constructor
    · intro h
      obtain ⟨s,e,d⟩ := normal _ (Or.inl (by simp [twistAlex,eval1]; ring)) h
      norm_num [twistAlex,evalNeg1,signPow] at e
      have es : 1 - 4*a = s*s := by omega
      let m := s.natAbs / 2
      refine ⟨m, ?_⟩
      have hs : s = 2*(m : ℤ)+1 ∨ s = -(2*(m : ℤ)+1) := by
        have hodd : s%2 ≠ 0 := by
          intro h0
          have : (s*s)%2 = 0 := by rw [Int.mul_emod,h0]; decide
          omega
        unfold m
        omega
      rcases hs with hs|hs <;> rw [hs] at es <;> linarith
    · rintro ⟨m,rfl⟩
      refine ⟨[((m : ℤ)+1,1), (-(m : ℤ),0)],0,Or.inl ?_⟩
      intro k
      norm_num [twistAlex, lShift, lMul, lInv, coeff]
      split_ifs <;> ring
  have check (k r : ℕ) : hasPronic k r = true ↔ ∃ m ≤ r, m*(m+1) = k := by
    induction r with
    | zero => simp [hasPronic]
    | succ r ih =>
      rw [hasPronic, Bool.or_eq_true, decide_eq_true_eq, ih]
      constructor
      · rintro (e|⟨m,l,e⟩)
        · exact ⟨r+1,le_rfl,e⟩
        · exact ⟨m,by omega,e⟩
      · rintro ⟨m,l,e⟩
        rcases l.eq_or_lt with rfl|lt
        · exact Or.inl e
        · exact Or.inr ⟨m,by omega,e⟩
  have test (a : ℤ) : isNegPronic a = true ↔ ∃ m : ℕ, a = -((m : ℤ)*(m+1)) := by
    unfold isNegPronic
    split
    · rw [check]
      constructor
      · rintro ⟨m,_,e⟩
        have ee : (m : ℤ)*(m+1) = ↑(-a).toNat := by exact_mod_cast e
        exact ⟨m,by omega⟩
      · rintro ⟨m,rfl⟩
        refine ⟨m,?_,?_⟩
        · rw [neg_neg]
          have : (m : ℤ) ≤ m*(m+1 : ℤ) := by nlinarith
          omega
        · rw [neg_neg, ← show ((m*(m+1) : ℕ) : ℤ) = m*(m+1 : ℤ) by simp,
            Int.toNat_natCast]
    · simp only [Bool.false_eq_true, false_iff, not_exists]
      intro m
      nlinarith
  have count (r : ℕ) (a : ℤ) (B : ℕ) (h : -(↑B * ((B : ℤ)+1)) < a) :
      countInRange a r isNegPronic ≤ B := by
    induction r generalizing a B with
    | zero => simp [countInRange]
    | succ r ih =>
      rw [countInRange]
      split
      · rename_i e
        obtain ⟨m,rfl⟩ := (test a).mp e
        have lt : m < B := by
          by_contra! h'
          have : (B : ℤ) ≤ m := by exact_mod_cast h'
          nlinarith
        have := ih (-((m : ℤ)*(m+1))+1) m (by omega)
        omega
      · simpa using ih (a+1) B (by omega)
  have bound (N B : ℕ) (h : N < B*(B+1)) : countFMTwist N ≤ B := by
    apply count
    exact neg_lt_neg (by exact_mod_cast h)
  have exclude (p : LPoly) (l : ℤ) (hl : 0 ≤ l)
      (e : l*l < |evalNeg1 p|) (f : |evalNeg1 p| < (l+1)*(l+1)) : ¬ isFoxMilnor p := by
    intro h
    obtain ⟨s,hs⟩ := square p h
    have eq : |evalNeg1 p| = |s| * |s| := by
      rcases hs with hs|hs <;> simp [hs,abs_mul]
    rw [eq] at e f
    rcases le_or_gt |s| l with a|a
    · nlinarith [abs_nonneg s]
    · have : l+1 ≤ |s| := by omega
      nlinarith
  refine ⟨⟨square,normal⟩,fun a => ⟨twist a,(test a).trans (twist a).symm⟩,
    ⟨exclude _ 1 ?_ ?_ ?_,exclude _ 2 ?_ ?_ ?_,exclude _ 2 ?_ ?_ ?_,
     exclude _ 2 ?_ ?_ ?_,(twist _).mpr ⟨1,by decide⟩,
     exclude _ 3 ?_ ?_ ?_,exclude _ 3 ?_ ?_ ?_⟩,bound,?_⟩
  all_goals try decide
  intro D hD N hN
  let B := Nat.sqrt N + 1
  have up : N < B*B := Nat.lt_succ_sqrt N
  have lo := Nat.sqrt_le N
  have h := bound N B (by nlinarith)
  have le : D ≤ Nat.sqrt N := Nat.le_sqrt.mpr hN
  have := Nat.mul_le_mul le h
  unfold B at *
  nlinarith [Nat.sqrt_le_self N]
