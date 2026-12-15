import OMAStatements.S_mo_127351
import Mathlib

/-!
Cancel multiplication by p using torsion freeness. Lift divisibility by induction.
For surjectivity, take successive digits of the residual and use completeness
to sum them. Separation kills the difference from the desired image.
-/

open OMA.S_mo_127351 in
theorem OMA.solution : type_of% @OMA.S_mo_127351.main := by
  have az {W : WittRing} {p} (D : DieudonneMod W p) (x : D.M) :
      D.add x D.zero = x := (D.add_comm _ _).trans (D.zero_add x)
  have cancel {W : WittRing} {p} (D : DieudonneMod W p) (x y z : D.M)
      (e : D.add x y = D.add x z) : y = z := by
    have h := congrArg (fun t => D.add (D.neg x) t) e
    rw [← D.add_assoc, ← D.add_assoc, D.add_comm (D.neg x) x, D.add_neg,
      D.zero_add, D.zero_add] at h
    exact h
  have diff {W : WittRing} {p} (D : DieudonneMod W p) (x y z : D.M) :
      D.add x (D.neg y) = z ↔ x = D.add y z := by
    constructor
    · rintro rfl'
      rw [← rfl', D.add_comm x, ← D.add_assoc, D.add_neg, D.zero_add]
    · intro h
      rw [h, D.add_comm y, D.add_assoc, D.add_neg, az]
  have zero {W : WittRing} {p} (D : DieudonneMod W p) (a : W.R) :
      D.smul a D.zero = D.zero := by
    apply cancel D (D.smul a D.zero)
    rw [← D.smul_add, D.zero_add, az]
  have pinj {W : WittRing} {p} (D : DieudonneMod W p) (ht : IsPTorsionFree D) :
      Function.Injective (D.smul (W.ofNat p)) := by
    intro x y e
    have h : D.add x (D.neg y) = D.zero := by
      apply ht
      rw [D.smul_add, e, ← D.smul_add, D.add_neg, zero]
    exact ((diff D _ _ _).mp h).trans (az D y)
  have one {W : WittRing} {p} (D : DieudonneMod W p) (x : D.M) :
      DivByPow D 1 x ↔ ∃ z, x = D.smul (W.ofNat p) z := by
    simp only [DivByPow, WittRing.pow, W.one_mul]
  have succ {W : WittRing} {p} (D : DieudonneMod W p) (n : ℕ) (x : D.M) :
      D.smul (W.pow (W.ofNat p) (n+1)) x =
        D.smul (W.ofNat p) (D.smul (W.pow (W.ofNat p) n) x) := by
    rw [WittRing.pow, W.mul_comm, D.mul_smul]
  have inj {W : WittRing} {p} (D : DieudonneMod W p) (ht : IsPTorsionFree D) :
      Function.Injective D.F ∧ Function.Injective D.V := by
    constructor
    · intro x y e
      apply pinj D ht
      rw [← D.VF, ← D.VF, e]
    · intro x y e
      apply pinj D ht
      rw [← D.FV, ← D.FV, e]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro W p D ht
    obtain ⟨hf, hv⟩ := inj D ht
    refine ⟨fun _ _ e => hf e, fun _ _ e => hv e, ?_, ?_⟩
    · have shift (f : D.M → D.M) (n : ℕ) (x : D.M) :
          iterEnd f (n+1) x = iterEnd f n (f x) := by
        induction n with
        | zero => rfl
        | succ n ih => exact congrArg f ih
      have it (f g : D.M → D.M) (h : ∀ x, f (g x) = D.smul (W.ofNat p) x)
          (k : ∀ x, g (f x) = D.smul (W.ofNat p) x) (n : ℕ) (x : D.M) :
          iterEnd f n (iterEnd g n x) = D.smul (W.pow (W.ofNat p) n) x := by
        induction n generalizing x with
        | zero => exact (D.one_smul x).symm
        | succ n ih =>
          have comm (m : ℕ) (a : D.M) : f (iterEnd g m a) = iterEnd g m (f a) := by
            induction m with
            | zero => rfl
            | succ m hm => rw [iterEnd, iterEnd, ← hm, h, k]
          rw [shift f, comm, shift g, k, ih, WittRing.pow, D.mul_smul]
      exact fun n x => ⟨it D.F D.V D.FV D.VF n x, it D.V D.F D.VF D.FV n x⟩
    · intro x
      simp only [one]
      constructor
      · apply exists_congr
        intro y
        rw [← D.FV, hf.eq_iff]
      · apply exists_congr
        intro y
        rw [← D.VF, hv.eq_iff]
  · intro W p A B f ht
    obtain ⟨hf, hv⟩ := inj B ht
    have mz : f.toFun A.zero = B.zero := by
      apply cancel B (f.toFun A.zero)
      rw [← f.map_add, A.zero_add, az]
    have md (x y : A.M) :
        f.toFun (A.add x (A.neg y)) = B.add (f.toFun x) (B.neg (f.toFun y)) := by
      apply cancel B (f.toFun y)
      rw [← f.map_add, A.add_comm x, ← A.add_assoc, A.add_neg, A.zero_add,
        B.add_comm (f.toFun x), ← B.add_assoc, B.add_neg, B.zero_add]
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro h x
        apply hf
        rw [← h, A.FV, f.map_smul, B.FV]
      · intro h x
        apply hv
        rw [← h, A.VF, f.map_smul, B.VF]
    · intro hs h
      have lift (n : ℕ) (x : A.M) (e : DivByPow B n (f.toFun x)) : DivByPow A n x := by
        induction n generalizing x with
        | zero => exact ⟨x, (A.one_smul x).symm⟩
        | succ n ih =>
          obtain ⟨z, hz⟩ := e
          rw [succ] at hz
          obtain ⟨w, hw⟩ := (one A x).mp (h x ((one B _).mpr ⟨_, hz⟩))
          rw [hw, f.map_smul] at hz
          obtain ⟨v, hv'⟩ := ih w ⟨z, pinj B ht hz⟩
          exact ⟨v, by rw [hw, hv', succ]⟩
      refine ⟨lift, ?_⟩
      intro x y he
      have e : A.add x (A.neg y) = A.zero := by
        apply hs
        intro n
        apply lift
        exact ⟨f.toFun A.zero, by rw [md, he, B.add_neg, mz, zero]⟩
      exact ((diff A _ _ _).mp e).trans (az A y)
    · intro hc hs h y
      have step (b : B.M) : ∃ a : A.M, ∃ r : B.M,
          b = B.add (f.toFun a) (B.smul (W.ofNat p) r) := by
        obtain ⟨a, ha⟩ := h b
        obtain ⟨r, hr⟩ := (one B _).mp ha
        exact ⟨a, r, (diff B _ _ _).mp hr⟩
      choose digit rem recEq using step
      let r := fun n => iterEnd rem n y
      let c := fun n => digit (r n)
      have partialEq (n : ℕ) : y = B.add (f.toFun (pPartialSum A c n))
          (B.smul (W.pow (W.ofNat p) n) (r n)) := by
        induction n with
        | zero => rw [pPartialSum, mz, B.zero_add, WittRing.pow, B.one_smul]; rfl
        | succ n ih =>
          rw [pPartialSum, f.map_add, f.map_smul, WittRing.pow, B.mul_smul, B.add_assoc,
            ← B.smul_add]
          exact ih.trans (congrArg (fun t => B.add (f.toFun (pPartialSum A c n))
            (B.smul (W.pow (W.ofNat p) n) t)) (recEq (r n)))
      obtain ⟨s, hsum⟩ := hc c
      refine ⟨s, ?_⟩
      have e : B.add y (B.neg (f.toFun s)) = B.zero := by
        apply hs
        intro n
        obtain ⟨z, hz⟩ := hsum n
        refine ⟨B.add (r n) (B.neg (f.toFun z)), (diff B _ _ _).mpr ?_⟩
        rw [(diff A _ _ _).mp hz, f.map_add, f.map_smul, B.add_assoc, ← B.smul_add,
          B.add_comm (r n), ← B.add_assoc, B.add_neg, B.zero_add]
        exact partialEq n
      exact (((diff B _ _ _).mp e).trans (az B _)).symm
  · intro W p D φ
    have fi : Function.Injective W.frob := Function.LeftInverse.injective W.frob_inv_left
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y
      rw [dualF, D.V_add, φ.map_add, W.frob_add]
      rfl
    · intro a x
      rw [dualF, D.V_smul, φ.map_smul, W.frob_mul, W.frob_inv_right]
      rfl
    · intro x y
      apply fi
      simp only [dualV, D.F_add, φ.map_add, W.frob_add, W.frob_inv_right]
    · intro a x
      apply fi
      simp only [dualV, D.F_smul, φ.map_smul, W.frob_mul, W.frob_inv_right]
    · intro x
      rw [W.frob_inv_right, W.frob_inv_left, D.FV, D.VF, φ.map_smul]
      exact ⟨rfl, rfl⟩
  · intro p _ v
    refine ⟨rfl, rfl, ?_, rfl, rfl, ?_⟩
    · constructor
      · rintro ⟨⟨a, _⟩, w, _, b⟩
        exact ⟨a, (dvd_sub_left (dvd_mul_right p w.2)).mp b⟩
      · rintro ⟨a, b⟩
        exact ⟨⟨a, dvd_mul_right p v.2⟩, (0, 0), by simp [ordF, a, b]⟩
    · constructor
      · rintro ⟨_, a⟩
        exact ⟨(v.2, 0), by simp [ssF, show p ∣ v.1 from a]⟩
      · rintro ⟨w, a, _⟩
        exact ⟨dvd_mul_right p v.2, (dvd_sub_left (dvd_mul_right p w.2)).mp a⟩
