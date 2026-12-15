import OMAStatements.S_mo_156092
import Mathlib

/-!
Expand products of sums of squares by induction. With two invertible,
write every element as a difference of squares. Apply the cone axiom to all signs.
-/

open OMA.S_mo_156092 in
theorem OMA.solution : type_of% @OMA.S_mo_156092.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R
    let _ : Add R.Carrier := ⟨R.add⟩
    let _ : Mul R.Carrier := ⟨R.mul⟩
    let _ : Neg R.Carrier := ⟨R.neg⟩
    let _ : Zero R.Carrier := ⟨R.zero⟩
    let _ : One R.Carrier := ⟨R.one⟩
    let _ : _root_.CommRing R.Carrier := _root_.CommRing.ofMinimalAxioms
      R.add_assoc R.zero_add (fun x => (R.add_comm _ _).trans (R.add_neg_cancel x))
      R.mul_assoc R.mul_comm R.one_mul R.left_distrib
    refine ⟨⟨.zero, ?_, InSOS.add, ?_, InSOS.sq⟩, ?_⟩
    · simpa only [R.one_mul] using @InSOS.sq R R.one
    · intro a b ha hb
      change InSOS R (a*b)
      induction ha with
      | zero => change InSOS R (0*b); rw [zero_mul]; exact .zero
      | add x y _ _ hx hy =>
        change InSOS R ((x+y)*b)
        rw [add_mul]
        exact .add _ _ hx hy
      | sq x =>
        change InSOS R (x*x*b)
        induction hb with
        | zero => change InSOS R (x*x*0); rw [mul_zero]; exact .zero
        | sq y =>
          change InSOS R (x*x*(y*y))
          rw [show x*x*(y*y) = (x*y)*(x*y) by ring]
          exact .sq _
        | add y z _ _ hy hz =>
          change InSOS R (x*x*(y+z))
          rw [mul_add]
          exact .add _ _ hy hz
    · rintro T ⟨h,_,a,_,s⟩ x hx
      induction hx with
      | zero => exact h
      | sq x => exact s x
      | add x y _ _ hx hy => exact a x y hx hy
  · rintro R ⟨t, ht⟩
    let _ : Add R.Carrier := ⟨R.add⟩
    let _ : Mul R.Carrier := ⟨R.mul⟩
    let _ : Neg R.Carrier := ⟨R.neg⟩
    let _ : Zero R.Carrier := ⟨R.zero⟩
    let _ : One R.Carrier := ⟨R.one⟩
    let _ : _root_.CommRing R.Carrier := _root_.CommRing.ofMinimalAxioms
      R.add_assoc R.zero_add (fun x => (R.add_comm _ _).trans (R.add_neg_cancel x))
      R.mul_assoc R.mul_comm R.one_mul R.left_distrib
    change (1+1)*t = 1 at ht
    have diff (x : R.Carrier) : ∃ u v : R.Carrier, x = u*u + -(v*v) := by
      refine ⟨x*t+t, x*t-t, ?_⟩
      linear_combination -x*((1+1)*t+1)*ht
    refine ⟨diff, ?_⟩
    rintro T ⟨z,o,a,m,s⟩
    have mul (x b : R.Carrier) (hb : Support R T b) : T (x*b) := by
      obtain ⟨u,v,rfl⟩ := diff x
      rw [show (u*u + -(v*v))*b = u*u*b + v*v*(-b) by ring]
      exact a _ _ (m _ _ (s u) hb.1) (m _ _ (s v) hb.2)
    refine ⟨⟨z, ?_⟩, ?_, ?_, ?_, ?_⟩
    · change T (-0); rwa [neg_zero]
    · intro x y hx hy
      refine ⟨a _ _ hx.1 hy.1, ?_⟩
      change T (-(x+y))
      rw [neg_add]
      exact a _ _ hx.2 hy.2
    · intro x hx
      refine ⟨hx.2, ?_⟩
      change T (- -x)
      rw [neg_neg]
      exact hx.1
    · intro x b hb
      refine ⟨mul x b hb, ?_⟩
      change T (-(x*b))
      rw [← neg_mul]
      exact mul _ _ hb
    · intro h x
      simpa only [mul_one] using mul x 1 ⟨o,h⟩
  · rintro R P ⟨p,h,c⟩
    let _ : Add R.Carrier := ⟨R.add⟩
    let _ : Mul R.Carrier := ⟨R.mul⟩
    let _ : Neg R.Carrier := ⟨R.neg⟩
    let _ : Zero R.Carrier := ⟨R.zero⟩
    let _ : One R.Carrier := ⟨R.one⟩
    let _ : _root_.CommRing R.Carrier := _root_.CommRing.ofMinimalAxioms
      R.add_assoc R.zero_add (fun x => (R.add_comm _ _).trans (R.add_neg_cancel x))
      R.mul_assoc R.mul_comm R.one_mul R.left_distrib
    refine ⟨fun x => c x x (p.2.2.2.2 x), fun hs => h hs.2, ?_⟩
    intro x y hs
    change P (x*y) ∧ P (-(x*y)) at hs
    change (P x ∧ P (-x)) ∨ (P y ∧ P (-y))
    have d (u v : R.Carrier) : P (u*v) → P u ∨ P (-v) := c u v
    have h1 := d x y hs.1
    have h2 := d (-x) y (by rw [neg_mul]; exact hs.2)
    have h3 := d x (-y) (by rw [mul_neg]; exact hs.2)
    have h4 := d (-x) (-y) (by rw [neg_mul_neg]; exact hs.1)
    rw [neg_neg] at h3 h4
    tauto
  · intro A B φ
    have pull (T : B.Carrier → Prop) (h : IsPreordering B T) :
        IsPreordering A (fun a => T (φ.toFun a)) := by
      rcases h with ⟨z,o,a,m,s⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · change T (φ.toFun A.zero); rw [φ.map_zero]; exact z
      · change T (φ.toFun A.one); rw [φ.map_one]; exact o
      · intro x y hx hy; rw [φ.map_add]; exact a _ _ hx hy
      · intro x y hx hy; rw [φ.map_mul]; exact m _ _ hx hy
      · intro x; rw [φ.map_mul]; exact s _
    refine ⟨?_, pull, ?_⟩
    · intro x hx
      induction hx with
      | zero => rw [φ.map_zero]; exact .zero
      | sq x => rw [φ.map_mul]; exact .sq _
      | add x y _ _ hx hy => rw [φ.map_add]; exact .add _ _ hx hy
    · rintro P ⟨p,h,c⟩
      refine ⟨pull _ p, ?_, ?_⟩
      · change ¬ P (φ.toFun (A.neg A.one)); rw [φ.map_neg, φ.map_one]; exact h
      · intro a b hab
        rw [φ.map_mul] at hab
        change P (φ.toFun a) ∨ P (φ.toFun (A.neg b))
        rw [φ.map_neg]
        exact c _ _ hab
