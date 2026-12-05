import OMAStatements.S_oeis_a245713
import Mathlib

/-!
Encode a pair (b, p) by key = (b^p)^2 + b: this is injective and its order refines the order
of the value b^p. The range of key is an infinite set of naturals, hence order-isomorphic to ℕ;
enumerating the pairs along this isomorphism gives a sorted enumeration of the values.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a245713.main := by
  classical
  let P := OMA.S_oeis_a245713.PowerPair
  let key : P → ℕ := fun x => (x.1.1 ^ x.1.2) ^ 2 + x.1.1
  have hb : ∀ x : P, x.1.1 ≤ x.1.1 ^ x.1.2 := fun x =>
    Nat.le_self_pow (by omega) _
  have hval : ∀ x y : P, key x ≤ key y → x.1.1 ^ x.1.2 ≤ y.1.1 ^ y.1.2 := by
    intro x y hxy
    by_contra hc
    rw [not_le] at hc
    have h1 : (y.1.1 ^ y.1.2 + 1) ^ 2 ≤ (x.1.1 ^ x.1.2) ^ 2 := Nat.pow_le_pow_left hc 2
    have h2 := hb y
    have h3 : key y < (y.1.1 ^ y.1.2 + 1) ^ 2 := by
      simp only [key]
      nlinarith
    have h4 : (x.1.1 ^ x.1.2) ^ 2 ≤ key x := by
      simp only [key]
      omega
    omega
  have hinj : Function.Injective key := by
    intro x y hxy
    have hv : x.1.1 ^ x.1.2 = y.1.1 ^ y.1.2 :=
      le_antisymm (hval x y hxy.le) (hval y x hxy.ge)
    have hbase : x.1.1 = y.1.1 := by
      simp only [key] at hxy
      rw [hv] at hxy
      omega
    have hexp : x.1.2 = y.1.2 := by
      rw [hbase] at hv
      exact Nat.pow_right_injective y.2.1 hv
    exact Subtype.ext (Prod.ext hbase hexp)
  have hPinf : Infinite P := by
    have hi : Function.Injective (fun m : ℕ => (⟨(2, m + 3), by omega⟩ : P)) := by
      intro m m' h
      have := congrArg (fun x : P => x.1.2) h
      simp only at this
      omega
    exact Infinite.of_injective _ hi
  have hs : (Set.range key).Infinite := Set.infinite_range_of_injective hinj
  have : Infinite ↥(Set.range key) := hs.to_subtype
  let e : ℕ ≃o ↥(Set.range key) := Nat.Subtype.orderIsoOfNat (Set.range key)
  let k : P ≃ ↥(Set.range key) := Equiv.ofInjective key hinj
  let t : OMA.S_oeis_a245713.LaterIndex ≃ ℕ :=
    { toFun := fun n => n.1 - 2
      invFun := fun m => ⟨m + 2, by omega⟩
      left_inv := fun n => Subtype.ext (by simp only; omega)
      right_inv := fun m => by simp only; omega }
  let w : OMA.S_oeis_a245713.LaterIndex ≃ P := t.trans (e.toEquiv.trans k.symm)
  have hkw : ∀ n, key (w n) = ((e (t n) : ↥(Set.range key)) : ℕ) := by
    intro n
    have h := k.apply_symm_apply (e (t n))
    rw [← h]
    rfl
  have hmono : ∀ n n' : OMA.S_oeis_a245713.LaterIndex, n.1 ≤ n'.1 →
      (w n).1.1 ^ (w n).1.2 ≤ (w n').1.1 ^ (w n').1.2 := by
    intro n n' hnn
    apply hval
    rw [hkw, hkw]
    have ht : t n ≤ t n' := by
      show n.1 - 2 ≤ n'.1 - 2
      omega
    exact e.monotone ht
  refine ⟨fun i => if h : 2 ≤ i.1 then (w ⟨i.1, h⟩).1.1 ^ (w ⟨i.1, h⟩).1.2 else 1, ?_, w, ?_, ?_⟩
  · simp
  · intro n
    simp only [dif_pos n.2]
  · intro i j hij
    have hij' : i.1 ≤ j.1 := hij
    by_cases hi : 2 ≤ i.1
    · have hj : 2 ≤ j.1 := by omega
      simp only [dif_pos hi, dif_pos hj]
      exact hmono ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij'
    · simp only [dif_neg hi]
      split_ifs with hj
      · exact Nat.one_le_pow _ _ (by have := (w ⟨j.1, hj⟩).2.1; omega)
      · exact le_rfl
