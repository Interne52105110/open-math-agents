import OMAStatements.S_mo_206438
import Mathlib

/-!
Cancel nonzero scalars to separate central characters and to detect the
off-diagonal term of a Jordan extension. Test coordinate characters on
basis vectors. Pascal's recurrence doubles the total dimension and cancels
successive terms of the alternating sum.
-/

open OMA.S_mo_206438 in
theorem OMA.solution : type_of% @OMA.S_mo_206438.main := by
  have nz {G K V : Type} {D : GroupData G} {F : FieldData K}
      (M : GModule D F V) {a : K} {v : V} (ha : a ≠ F.zero) (hv : v ≠ M.vzero) :
      M.smul a v ≠ M.vzero := by
    intro e
    have h := congrArg (M.smul (F.inv a)) e
    rw [← M.smul_assoc, F.mul_comm, F.mul_inv_cancel _ ha, M.smul_one, M.smul_zero_vec] at h
    exact hv h
  have vanish {G K V W : Type} {D : GroupData G} {F : FieldData K}
      (M : GModule D F V) (N : GModule D F W) (Z : G → Prop) (a b : G → K)
      (ha : HasCentralCharOn M Z a) (hb : HasCentralCharOn N Z b)
      (diff : ∃ z, Z z ∧ a z ≠ b z) (f : GHom M N) (v : V) :
      f.toFun v = N.vzero := by
    obtain ⟨z, hz, ne⟩ := diff
    have h := f.map_act z v
    rw [ha z hz, hb z hz, f.map_smul] at h
    have hn : F.add (F.neg (a z)) (b z) ≠ F.zero := by
      intro e
      have t := congrArg (F.add (a z)) e
      rw [← F.add_assoc, F.add_comm (a z), F.add_left_neg, F.zero_add, F.add_zero] at t
      exact ne t.symm
    by_contra hv
    apply nz N hn hv
    rw [N.add_smul, ← h, ← N.add_smul, F.add_left_neg, N.smul_zero_scalar]
  have detect {G K V : Type} {D : GroupData G} {F : FieldData K}
      (M : GModule D F V) (φ : AdditiveChar D F) {z : G} {a : K}
      (ha : a ≠ F.zero) (hc : ∀ v, M.act z v = M.smul a v)
      (x : V × V) (hx : x.2 ≠ M.vzero)
      (e : (jordanExt M φ).act z x = (jordanExt M φ).smul a x) :
      φ.toFun z = F.zero := by
    have h := congrArg Prod.fst e
    change M.vadd (M.act z x.1) (M.smul (φ.toFun z) (M.act z x.2)) = M.smul a x.1 at h
    rw [hc, hc] at h
    have t := congrArg (M.vadd (M.vneg (M.smul a x.1))) h
    rw [← M.vadd_assoc, M.vadd_left_neg, M.vzero_add] at t
    by_contra hn
    exact nz M hn (nz M ha hx) t
  refine ⟨⟨@vanish, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro G K W D F P N Z a b ha hb h i
    exact vanish (P.mod i) N Z a b (ha i) hb h
  · intro G K V D F M η Z a h z hz v
    change M.smul _ (M.act z v) = M.smul (F.mul _ _) v
    rw [h z hz, M.smul_assoc]
  · intro G K V W D F M N η
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  · intro G K V D F M φ
    exact ⟨fun _ => rfl, fun _ _ e => congrArg Prod.fst e, fun v => ⟨(M.vzero, v), rfl⟩⟩
  · intro G K V D F M φ Z a h ha hv
    obtain ⟨v, hne⟩ := hv
    constructor
    · intro he z hz
      exact detect M φ (ha z hz) (h z hz) (v, v) hne (he z hz _)
    · intro he z hz x
      apply Prod.ext
      · change M.vadd (M.act z x.1) (M.smul (φ.toFun z) _) = M.smul (a z) x.1
        rw [he z hz, M.smul_zero_scalar, M.vadd_zero, h z hz]
      · exact h z hz x.2
  · intro G K V D F M φ Z a h hv hz hs
    obtain ⟨v, hne⟩ := hv
    obtain ⟨z, mem, ha, hp⟩ := hz
    obtain ⟨s, sec⟩ := hs
    apply hp
    apply detect M φ ha (h z mem) (s.toFun v)
    · have eq : (s.toFun v).2 = v := sec v
      rw [eq]
      exact hne
    · rw [← s.map_act, h z mem, s.map_smul]
  · intro K F n
    have cancel (x y b : K) (e : F.add x b = F.add y b) : x = y := by
      have t := congrArg (fun z => F.add z (F.neg b)) e
      rw [F.add_assoc, F.add_assoc, F.add_comm b, F.add_left_neg, F.add_zero, F.add_zero] at t
      exact t
    have step (i : ℤ) : intCastK F (i + 1) = F.add (intCastK F i) F.one := by
      cases i with
      | ofNat i => rfl
      | negSucc i =>
        apply cancel _ _ (natCastK F i)
        change _ = F.add (F.add (F.neg (natCastK F (i + 1))) F.one) (natCastK F i)
        rw [F.add_assoc, F.add_comm F.one, ← show natCastK F (i + 1) = F.add (natCastK F i) F.one from rfl, F.add_left_neg]
        cases i with
        | zero => exact F.add_zero _
        | succ i => exact F.add_left_neg _
    have plus (i j : ℤ) : intCastK F (i + j) = F.add (intCastK F i) (intCastK F j) := by
      have pos (x : ℤ) (m : ℕ) :
          intCastK F (x + (m : ℤ)) = F.add (intCastK F x) (intCastK F (m : ℤ)) := by
        induction m with
        | zero => rw [Nat.cast_zero, add_zero]; exact (F.add_zero _).symm
        | succ m ih => rw [Nat.cast_succ, ← add_assoc, step, ih, step, F.add_assoc]
      cases j with
      | ofNat m => exact pos i m
      | negSucc m =>
        apply cancel _ _ (intCastK F ((m + 1 : ℕ) : ℤ))
        rw [← pos, F.add_assoc, ← pos, add_assoc,
          show Int.negSucc m + ((m + 1 : ℕ) : ℤ) = 0 by omega, add_zero]
        exact (F.add_zero _).symm
    have basis (j k : Fin n) : znCoordChar F j (znBasis k) =
        if j.val = k.val then F.one else F.zero := by
      unfold znCoordChar znBasis
      split
      · exact F.zero_add _
      · rfl
    refine ⟨fun j => ⟨rfl, fun a b => plus (a j) (b j), basis j⟩, ?_⟩
    have sum (m : ℕ) (f : Fin m → K) (j : ℕ) (x : K)
        (hf : ∀ i, f i = if i.val = j then x else F.zero) :
        kFinSum F f = if j < m then x else F.zero := by
      induction m with
      | zero => rw [kFinSum, if_neg (Nat.not_lt_zero _)]
      | succ m ih =>
        rw [kFinSum, ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hf _), hf]
        change F.add (if j < m then x else F.zero) (if m = j then x else F.zero) = _
        by_cases h : j < m
        · rw [if_pos h, if_neg (by omega : m ≠ j), if_pos (by omega : j < m + 1), F.add_zero]
        · rw [if_neg h, F.zero_add]
          by_cases e : m = j
          · rw [if_pos e, if_pos (by omega : j < m + 1)]
          · rw [if_neg e, if_neg (by omega : ¬ j < m + 1)]
    intro c h j
    specialize h (znBasis j)
    rw [sum _ _ j.val (c j) (by
      intro i
      rw [basis]
      split
      · rename_i e
        rw [Fin.ext e, F.mul_one]
      · exact F.mul_zero _), if_pos j.isLt] at h
    exact h
  · have zero (d : ℕ → ℕ) (n : ℕ) : kunnethDim d n 0 = d 0 := by
      simp [kunnethDim, natSumIncl, binom]
    have shift (f : ℕ → ℕ) (m : ℕ) :
        natSumIncl f (m + 1) = f 0 + natSumIncl (fun i => f (i + 1)) m := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [natSumIncl, ih, add_assoc]
        rfl
    have add (f g : ℕ → ℕ) (m : ℕ) :
        natSumIncl (fun i => f i + g i) m = natSumIncl f m + natSumIncl g m := by
      induction m with
      | zero => rfl
      | succ m ih => simp only [natSumIncl, ih]; omega
    have base (d : ℕ → ℕ) : kunnethDim d 0 = d := by
      funext m
      have aux (k : ℕ) : natSumIncl (fun i => binom 0 i * d (m - i)) k = d m := by
        induction k with
        | zero => simp [natSumIncl, binom]
        | succ k ih => rw [natSumIncl, ih, binom, zero_mul, add_zero]
      exact aux m
    have recu (d : ℕ → ℕ) (n m : ℕ) :
        kunnethDim d (n + 1) (m + 1) = kunnethDim d n (m + 1) + kunnethDim d n m := by
      unfold kunnethDim
      rw [shift, shift (fun q => binom n q * d (m + 1 - q))]
      simp only [binom, Nat.succ_sub_succ_eq_sub, add_mul]
      rw [add (fun i => binom n i * d (m - i)) (fun i => binom n (i + 1) * d (m - i))]
      omega
    have supp (d : ℕ → ℕ) (D : ℕ) (h : ∀ p, D < p → d p = 0)
        (n m : ℕ) (hm : D + n < m) : kunnethDim d n m = 0 := by
      induction n generalizing m with
      | zero => rw [base]; exact h m hm
      | succ n ih =>
        cases m with
        | zero => omega
        | succ m => rw [recu, ih _ (by omega), ih _ (by omega), add_zero]
    refine ⟨zero, ?_, ?_, ?_⟩
    · intro d n
      induction n with
      | zero => rw [base, zero_mul, add_zero]
      | succ n ih => rw [recu d n 0, zero, ih, Nat.succ_mul, add_assoc]
    · intro d n D h
      induction n with
      | zero => rw [base, pow_zero, one_mul, Nat.add_zero]
      | succ n ih =>
        have aux (m : ℕ) : natSumIncl (kunnethDim d (n + 1)) m =
            2 * natSumIncl (kunnethDim d n) m - kunnethDim d n m := by
          have stronger (k : ℕ) : natSumIncl (kunnethDim d (n + 1)) k + kunnethDim d n k =
              2 * natSumIncl (kunnethDim d n) k := by
            induction k with
            | zero => rw [natSumIncl, natSumIncl, zero, zero, two_mul]
            | succ k hk => simp only [natSumIncl, recu]; omega
          have := stronger m
          omega
        rw [aux, Nat.add_succ, natSumIncl, supp d D h n _ (by omega), add_zero, Nat.sub_zero,
          ih, pow_succ]
        ring
    · intro d n D hn h
      cases n with
      | zero => omega
      | succ n =>
        have aux (m : ℕ) : intAltSum (kunnethDim d (n + 1)) m =
            altSign m * (kunnethDim d n m : ℤ) := by
          induction m with
          | zero => rw [intAltSum, zero, zero, show altSign 0 = 1 by rfl, one_mul]
          | succ m ih =>
            have hs : altSign (m + 1) = -altSign m := by
              unfold altSign
              split_ifs <;> omega
            rw [intAltSum, ih, hs, recu, Nat.cast_add]
            ring
        rw [aux, supp d D h n _ (by omega), Nat.cast_zero, mul_zero]
