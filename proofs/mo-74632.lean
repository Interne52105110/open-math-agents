import OMAStatements.S_mo_74632
import Mathlib

/-!
L is a submodule of the free module ℤ^n over a PID, so it has a finite basis.
For the equivalence: the i-th coordinate of the reduction of A x is the pairing of the
row G i with the reduction of x. Lifting u to an integer vector x puts x in L, so its
reduction is an integer combination of the reduced basis vectors; conversely each
reduced basis vector is orthogonal to every row, hence to M, and orthogonality is
preserved by linear combinations.
-/

theorem OMA.solution : type_of% @OMA.S_mo_74632.main := by
  intro k m n A _ G M L
  have hK : ∀ (x : Fin n → ℤ) (i : Fin m),
      OMA.S_mo_74632.reduceVector k m (A.mulVec x) i = ∑ j, G i j * (x j : ZMod k) := by
    intro x i
    show ((∑ j, A i j * x j : ℤ) : ZMod k) = _
    rw [Int.cast_sum]
    exact Finset.sum_congr rfl fun j _ => Int.cast_mul _ _
  refine ⟨⟨_, ⟨(Submodule.basisOfPid (Pi.basisFun ℤ (Fin n)) L).2⟩⟩, ?_⟩
  intro r b u
  constructor
  · intro h
    choose x hx using fun j => ZMod.intCast_surjective (u j)
    have hxL : x ∈ L := by
      show OMA.S_mo_74632.reduceVector k m (A.mulVec x) = 0
      funext i
      rw [hK, Pi.zero_apply]
      simp only [hx]
      exact h _ (Submodule.subset_span ⟨i, rfl⟩)
    have h1 : OMA.S_mo_74632.reduceVector k n ((⟨x, hxL⟩ : L) : Fin n → ℤ) =
        ∑ i, (b.repr ⟨x, hxL⟩ i) • OMA.S_mo_74632.reduceVector k n (b i).val := by
      conv_lhs => rw [← b.sum_repr ⟨x, hxL⟩]
      rw [Submodule.coe_sum, map_sum]
      simp only [Submodule.coe_smul, map_smul]
    have h2 : u = OMA.S_mo_74632.reduceVector k n ((⟨x, hxL⟩ : L) : Fin n → ℤ) :=
      (funext hx).symm
    rw [h2, h1]
    exact Submodule.sum_mem _ fun i _ => zsmul_mem (Submodule.subset_span (R := ZMod k)
      (Set.mem_range_self (f := fun i => OMA.S_mo_74632.reduceVector k n (b i).val) i)) _
  · intro hu
    have gen : ∀ i, ∀ v ∈ M, ∑ j, v j * ((b i).val j : ZMod k) = 0 := by
      intro i v hv
      have hy : OMA.S_mo_74632.reduceVector k m (A.mulVec (b i).val) = 0 := (b i).2
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨i', rfl⟩ := hv
        exact (hK _ i').symm.trans (congrFun hy i')
      | zero => simp
      | add v w _ _ hv hw =>
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hv, hw, add_zero]
      | smul a v _ hv =>
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [← Finset.mul_sum, hv, mul_zero]
    induction hu using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i, rfl⟩ := hw
      exact gen i
    | zero => simp
    | add w z _ _ hw hz =>
      intro v hv
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hw v hv, hz v hv, add_zero]
    | smul a w _ hw =>
      intro v hv
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ a]
      rw [← Finset.mul_sum, hw v hv, mul_zero]
