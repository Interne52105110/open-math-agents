import OMAStatements.S_mo_250616
import Mathlib

/-!
Determinants multiply and traces are cyclic by polynomial identities.
For the example take a diagonal representation over rational sequences
and pull back along multiplication by p on the index.
-/

open OMA.S_mo_250616 in
theorem OMA.solution : type_of% @OMA.S_mo_250616.main := by
  have laws (R : CommRingData) :
      Mat2.det R (Mat2.one R) = R.one ∧
      (∀ X Y, Mat2.det R (Mat2.mul R X Y) = R.mul (Mat2.det R X) (Mat2.det R Y)) ∧
      (∀ (f : RingEndo R) X, Mat2.det R (Mat2.map f X) = f.toFun (Mat2.det R X)) ∧
      (∀ (h : GL2 R) X, Mat2.tr R (Mat2.mul R (Mat2.mul R h.inv X) h.mat) =
        Mat2.tr R X) := by
    let _ : Add R.carrier := ⟨R.add⟩
    let _ : Mul R.carrier := ⟨R.mul⟩
    let _ : Neg R.carrier := ⟨R.neg⟩
    let _ : Zero R.carrier := ⟨R.zero⟩
    let _ : One R.carrier := ⟨R.one⟩
    let _ : CommRing R.carrier := CommRing.ofMinimalAxioms R.add_assoc R.zero_add
      (fun a => (R.add_comm _ _).trans (R.add_neg_cancel a))
      R.mul_assoc R.mul_comm R.one_mul R.left_distrib
    have ad (x y : R.carrier) : R.add x y = x + y := rfl
    have mu (x y : R.carrier) : R.mul x y = x * y := rfl
    have ne (x : R.carrier) : R.neg x = -x := rfl
    have z : R.zero = 0 := rfl
    have o : R.one = 1 := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [Mat2.det, Mat2.one, ad, mu, ne, z, o]
    · intro X Y
      simp only [Mat2.det, Mat2.mul, ad, mu, ne]
      ring
    · intro f X
      let g : R.carrier →+ R.carrier := AddMonoidHom.mk' f.toFun f.map_add
      have hn (a) : f.toFun (R.neg a) = R.neg (f.toFun a) := map_neg g a
      simp only [Mat2.det, Mat2.map, f.map_add, hn, f.map_mul]
    · intro h X
      have cyc (A B C : Mat2 R) :
          Mat2.tr R (Mat2.mul R (Mat2.mul R A B) C) =
          Mat2.tr R (Mat2.mul R (Mat2.mul R C A) B) := by
        simp only [Mat2.tr, Mat2.mul, ad, mu]
        ring
      rw [cyc, h.mul_inv]
      simp [Mat2.tr, Mat2.mul, Mat2.one, ad, mu, z, o]
  have mp {I : GroupData} {R : CommRingData} (ρ : GL2Rep I R) (t : I.carrier) (n) :
      (ρ.toFun (gpow I t n)).mat = Mat2.pow R (ρ.toFun t).mat n := by
    induction n with
    | zero => exact ρ.map_one
    | succ n ih => rw [gpow, ρ.map_mul, ih, Mat2.pow]
  have dp {I : GroupData} {R : CommRingData} (ρ : GL2Rep I R) (t : I.carrier) (n) :
      Mat2.det R (ρ.toFun (gpow I t n)).mat = rpow R (Mat2.det R (ρ.toFun t).mat) n := by
    induction n with
    | zero => rw [gpow, ρ.map_one, (laws R).1, rpow]
    | succ n ih => rw [gpow, ρ.map_mul, (laws R).2.1, ih, rpow]
  have sandwich (R : CommRingData) (A B X : Mat2 R)
      (h : Mat2.mul R A B = Mat2.one R) :
      Mat2.det R (Mat2.mul R (Mat2.mul R A X) B) = Mat2.det R X := by
    have d := (laws R).2.1
    rw [d, d, R.mul_comm _ (Mat2.det R X), R.mul_assoc, ← d, h, (laws R).1, R.mul_one]
  have transport {R : CommRingData} (f : RingEndo R) (h : GL2 R) (X Y : Mat2 R)
      (e : Mat2.map f X = Mat2.mul R (Mat2.mul R h.inv Y) h.mat) :
      f.toFun (Mat2.det R X) = Mat2.det R Y := by
    rw [← (laws R).2.2.1, e, sandwich R _ _ _ h.inv_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R I p t w c ρ h f hc hw he
    have e := transport f h _ _ (he t)
    rw [hc, ρ.map_mul, (laws R).2.1, hw, R.mul_one, dp] at e
    refine ⟨e, ?_, ?_⟩
    · rintro a b hab ⟨y, hy⟩ ha hp
      have dist (n) : rpow R (R.mul a b) n = R.mul (rpow R a n) (rpow R b n) := by
        induction n with
        | zero => simp [rpow, R.one_mul]
        | succ n ih =>
          simp only [rpow, ih]
          rw [R.mul_assoc, ← R.mul_assoc (rpow R b n), R.mul_comm (rpow R b n) a,
            R.mul_assoc, R.mul_assoc]
      rw [hab, f.map_mul, ha, dist, hp] at e
      have q := congrArg (R.mul y) e
      rwa [← R.mul_assoc, ← R.mul_assoc, R.mul_comm y a, hy, R.one_mul, R.one_mul] at q
    · intro h1
      have q := congrArg (Mat2.tr R) (he t)
      rw [hc, h1, I.mul_one, mp, GL2.invElem, (laws R).2.2.2] at q
      simpa only [Mat2.tr, Mat2.map, f.map_add] using q
  · intro R I p s t w ρ hc hw
    have h : Mat2.mul R (ρ.toFun s).mat (ρ.toFun (I.inv s)).mat = Mat2.one R := by
      rw [← ρ.map_mul, I.mul_inv_cancel, ρ.map_one]
    have q := congrArg (fun x => Mat2.det R (ρ.toFun x).mat) hc.symm
    rw [ρ.map_mul, (laws R).2.1, hw, R.mul_one, dp, ρ.map_mul, ρ.map_mul,
      sandwich R _ _ _ h] at q
    exact q
  · intro R I p t c ρ h f hc he
    have q := transport f h _ _ (he (gpow I t p))
    have fp (a) (n) : f.toFun (rpow R a n) = rpow R (f.toFun a) n := by
      induction n with
      | zero => exact f.map_one
      | succ n ih => rw [rpow, f.map_mul, ih, rpow]
    rwa [dp, fp, hc] at q
  · intro p hp
    let R : CommRingData := ⟨ℕ → ℚ, 0, 1, (· + ·), Neg.neg, (· * ·),
      add_assoc, zero_add, add_zero, add_comm, add_neg_cancel, mul_assoc, one_mul,
      mul_one, mul_comm, mul_add⟩
    let I : GroupData := ⟨ℕ → ℚˣ, 1, (· * ·), Inv.inv, mul_assoc, one_mul, mul_one,
      mul_inv_cancel, inv_mul_cancel⟩
    let D : (ℕ → ℚˣ) → Mat2 R := fun g => ⟨fun i => (g i : ℚ), 0, 0, 1⟩
    have d1 : D 1 = Mat2.one R := rfl
    have dm (g k : ℕ → ℚˣ) : Mat2.mul R (D g) (D k) = D (g*k) := by
      simp [Mat2.mul, D, R, funext_iff]
    let ρ : GL2Rep I R := ⟨fun g => ⟨D g, D g⁻¹,
      by rw [dm, mul_inv_cancel, d1], by rw [dm, inv_mul_cancel, d1]⟩,
      d1, fun g k => (dm g k).symm⟩
    let c : (ℕ → ℚˣ) → ℕ → ℚˣ := fun g i => g (i*p)
    let f : RingEndo R := ⟨fun g i => g (i*p), rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    let u : ℚˣ := Units.mk0 2 (by norm_num)
    let t : ℕ → ℚˣ := fun i => u^i
    have gp (n : ℕ) : gpow I t n = (t^n : ℕ → ℚˣ) := by
      induction n with
      | zero => rw [pow_zero]; rfl
      | succ n ih => rw [gpow, ih, pow_succ]
    have hc : c t = gpow I t p := by
      rw [gp]
      funext i
      exact pow_mul u i p
    have he (g) : Mat2.map f (ρ.toFun g).mat = (ρ.toFun (c g)).mat := rfl
    refine ⟨R, I, t, c, ρ, f, hc, he, ?_, ?_⟩
    · rw [← (laws R).2.2.1, he, hc, dp]
    · intro h
      have q := congrFun (show (fun i => Mat2.det R (D t) (i*p)) = Mat2.det R (D t) from h) 1
      have hlt : (2 : ℚ)^1 < 2^p := pow_lt_pow_right₀ (by norm_num) hp
      apply hlt.ne'
      simpa [Mat2.det, D, R, t, u] using q
