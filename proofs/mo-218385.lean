import OMAStatements.S_mo_218385
import Mathlib

/-!
Commuting the two images factors the trace of the squared norm.
Scale the tolerance by one plus the sum of the first factor norms.
-/

open OMA.S_mo_218385 in
theorem OMA.solution : type_of% @OMA.S_mo_218385.main := by
  intro A B C _ _ _ _ _ _ a b c f g sf sg comm _ tr pa _
  have norm (x : A) (y : B) : l2Norm c (f x * g y) = l2Norm a x * l2Norm b y := by
    have e : star (f x * g y) * (f x * g y) = f (star x * x) * g (star y * y) := by
      rw [star_mul, ← sf, ← sg, map_mul, map_mul, mul_assoc (g (star y)),
        ← mul_assoc (f (star x)), ← map_mul f, ← mul_assoc (g (star y)), ← comm, mul_assoc]
    unfold l2Norm
    rw [e, tr, Complex.mul_re, (pa x).2, zero_mul, sub_zero, Real.sqrt_mul (pa x).1]
  have liftU (y : B) (hy : IsTraceZeroUnitary b y) : IsTraceZeroUnitary c (g y) := by
    obtain ⟨hl, hr, ht⟩ := hy
    refine ⟨by rw [← sg, ← map_mul, hl, map_one], by rw [← sg, ← map_mul, hr, map_one], ?_⟩
    simpa [ht] using tr 1 y
  have eqn (y : B) (x : A) (u : B) :
      l2Norm c (f x * g u * g y - g y * (f x * g u)) =
        l2Norm a x * l2Norm b (u * y - y * u) := by
    rw [← norm, map_sub, map_mul, map_mul, mul_sub, ← mul_assoc (g y), ← comm,
      mul_assoc, mul_assoc]
  refine ⟨fun y hy => ⟨liftU y hy, fun x => comm x y, eqn y⟩, ?_⟩
  intro gamma n x u ε hε
  let W := (∑ i, l2Norm a (x i)) + 1
  have nn (i : Fin n) : 0 ≤ l2Norm a (x i) := Real.sqrt_nonneg _
  have pos : 0 < W := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => nn i) one_pos
  obtain ⟨y, hy, small⟩ := gamma n u (ε / W) (div_pos hε pos)
  refine ⟨g y, liftU y hy, ?_⟩
  apply lt_of_le_of_lt _ ((lt_div_iff₀' pos).mp small)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [eqn]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact (Finset.single_le_sum (f := fun j => l2Norm a (x j)) (fun j _ => nn j) hi).trans
    (le_add_of_nonneg_right zero_le_one)
