import OMAStatements.S_mo_81949
import Mathlib

/-!
Ideal membership descends to the quotient. Primality detects positive orders,
and the finite support gives a common exponent for the converse.
-/

open OMA.S_mo_81949 in
theorem OMA.solution : type_of% @OMA.S_mo_81949.main := by
  have eqz {R : OMA.S_mo_81949.CommRing} (I : OMA.S_mo_81949.Ideal R) (x : R.Carrier) :
      quotMk I x = quotMk I R.zero ↔ I.mem x := by
    have az (a) : R.add a R.zero = a := by rw [R.add_comm, R.zero_add]
    have lift : ∀ a b, QuotRel I a b → I.mem a = I.mem b := by
      intro a b h
      change I.mem (R.add a (R.neg b)) at h
      have e : R.add (R.add a (R.neg b)) b = a := by
        rw [R.add_assoc, R.add_left_neg, az]
      apply propext
      constructor
      · intro ha
        have k := I.add_mem (I.neg_mem h) ha
        have t : R.add (R.neg (R.add a (R.neg b))) a = b := by
          conv_lhs => rhs; rw [← e]
          rw [← R.add_assoc, R.add_left_neg, R.zero_add]
        rw [t] at k
        exact k
      · intro hb
        exact e ▸ I.add_mem h hb
    constructor
    · intro h
      have e : I.mem x = I.mem R.zero := congrArg (Quot.lift I.mem lift) h
      exact e.mpr I.zero_mem
    · intro h
      apply Quot.sound
      exact I.add_mem h (I.neg_mem I.zero_mem)
  have rad {R : OMA.S_mo_81949.CommRing} (s : DivisorSystem R) (D : EffDivisor s.Index)
      (x : R.Carrier) : radical (divisorialIdeal s D) x ↔ (divisorialIdeal s D.red).mem x := by
    constructor
    · rintro ⟨k,_,h⟩ i
      change s.valGe i x (min (D.coeff i) 1)
      by_cases hi : D.coeff i = 0
      · rw [hi]; exact s.valGe_zero_exp i x
      rw [Nat.min_eq_right (by omega : 1 ≤ D.coeff i)]
      have aux : ∀ n, s.valGe i (R.pow x n) 1 → s.valGe i x 1 := by
        intro n
        induction n with
        | zero =>
          intro hn
          have e := s.valGe_one i 1 hn
          contradiction
        | succ n ih =>
          intro hn
          exact (s.valGe_prime i (R.pow x n) x hn).elim ih id
      exact aux k (s.valGe_mono i _ (by omega : 1 ≤ D.coeff i) (h i))
    · intro h
      let l := D.support.map D.coeff
      refine ⟨l.sum + 1, Nat.succ_pos _, ?_⟩
      intro i
      by_cases hi : D.coeff i = 0
      · rw [hi]; exact s.valGe_zero_exp i _
      have bound : D.coeff i ≤ l.sum := by
        have hm : D.coeff i ∈ l := List.mem_map.mpr ⟨i,D.mem_support i (by omega),rfl⟩
        have aux (xs : List Nat) (hmem : D.coeff i ∈ xs) : D.coeff i ≤ xs.sum := by
          induction xs with
          | nil => contradiction
          | cons a xs ih =>
            rw [List.sum_cons]
            rcases List.mem_cons.mp hmem with he | he
            · omega
            · exact (ih he).trans (Nat.le_add_left _ _)
        exact aux l hm
      have hx := h i
      change s.valGe i x (min (D.coeff i) 1) at hx
      rw [Nat.min_eq_right (by omega : 1 ≤ D.coeff i)] at hx
      have aux (n) : s.valGe i (R.pow x n) n := by
        induction n with
        | zero => exact s.valGe_zero_exp i _
        | succ n ih => exact s.valGe_mul_ge i _ _ n 1 ih hx
      exact s.valGe_mono i _ (bound.trans (Nat.le_succ _)) (aux _)
  have nil {R : OMA.S_mo_81949.CommRing} (s : DivisorSystem R) (D : EffDivisor s.Index)
      (x : R.Carrier) : IsNilpotentMod (divisorialIdeal s D) x ↔ (divisorialIdeal s D.red).mem x := by
    rw [← rad]
    simp only [IsNilpotentMod, eqz, radical]
  have idem {R : OMA.S_mo_81949.CommRing} (s : DivisorSystem R) (D : EffDivisor s.Index)
      (x : R.Carrier) : (divisorialIdeal s D.red.red).mem x ↔ (divisorialIdeal s D.red).mem x := by
    have e : D.red.red.coeff = D.red.coeff := by
      funext i
      exact Nat.min_eq_left (Nat.min_le_right _ _)
    change (∀ i, s.valGe i x (D.red.red.coeff i)) ↔ ∀ i, s.valGe i x (D.red.coeff i)
    rw [e]
  have red (R : OMA.S_mo_81949.CommRing) (s : DivisorSystem R) (D : EffDivisor s.Index) :
      IsReducedQuot R (divisorialIdeal s D.red) :=
    fun x h => (eqz _ x).mpr ((idem s D x).mp ((nil s D.red x).mp h))
  refine ⟨fun _ s _ _ h x hx i => s.valGe_mono i x (h i) (hx i),
    fun _ s _ _ x y hx hy i => s.valGe_mul_ge i x y _ _ (hx i) (hy i), ?_, ?_,
    fun _ s => rad s, red, fun _ s => nil s, fun _ s D => ⟨fun _ => Nat.min_le_left _ _, idem s D⟩,
    ?_, red _ _ _⟩
  · intro R s f D h x
    refine ⟨h.2 x, ?_⟩
    rintro ⟨q,rfl⟩
    exact (divisorialIdeal s D).mul_mem_left q h.1
  · intro R s i
    exact ⟨fun h => absurd (s.valGe_one i 1 h) (by decide), s.valGe_prime i⟩
  · intro h
    have hx : (divisorialIdeal intTwoSystem doublePointDivisor.red).mem (2 : Int) :=
      fun _ => ⟨1,rfl⟩
    have k := (eqz (divisorialIdeal intTwoSystem doublePointDivisor) (2 : Int)).mp (h (2 : Int) ((nil intTwoSystem doublePointDivisor (2 : Int)).mpr hx))
    obtain ⟨q,hq⟩ := k ()
    change (2 : Int) = 4 * q at hq
    omega
