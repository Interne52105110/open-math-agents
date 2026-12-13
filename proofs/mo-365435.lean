import OMAStatements.S_mo_365435
import Mathlib

/-!
Reduction modulo the extended ideal gives the residue field by construction.
For uniqueness, products of two elements of the extended ideal lie in
every prime over m, since each coefficient can absorb the second factor.
-/

open OMA.S_mo_365435 in
theorem OMA.solution : type_of% @OMA.S_mo_365435.main := by
  intro A B _ _ _ _ m hm hn
  let I := m.map (algebraMap A B)
  let J := pinchIdeal A B m
  let f := pinchAlgebraMap A B m
  have hc : J.comap f = m :=
    (hm.eq_of_le (Ideal.comap_ne_top f (Ideal.comap_ne_top (pinchSubring A B m).subtype hn))
      (fun a ha => show algebraMap A B a ∈ I from Ideal.mem_map_of_mem (algebraMap A B) ha)).symm
  let q := Ideal.quotientMap J f hc.ge
  have hs : Function.Surjective q := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := x.property
    refine ⟨Ideal.Quotient.mk m a, ?_⟩
    rw [show q (Ideal.Quotient.mk m a) = Ideal.Quotient.mk J (f a) from rfl]
    symm
    apply Ideal.Quotient.eq.mpr
    exact ha
  let e := RingEquiv.ofBijective q ⟨Ideal.quotientMap_injective' hc.le, hs⟩
  have hj : J.IsMaximal := by
    exact Ideal.Quotient.maximal_of_isField J
      (MulEquiv.isField ((Ideal.Quotient.maximal_ideal_iff_isField_quotient m).mp hm)
        e.symm.toMulEquiv)
  refine ⟨⟨e⟩, hj, hc, ?_⟩
  intro P hp hP
  symm
  apply hj.eq_of_le hp.ne_top
  intro x hx
  have aux (y : B) (hy : y ∈ I) : ∀ z : B, ∀ hz : z ∈ I,
      (⟨y * z, 0, by simpa using I.mul_mem_left y hz⟩ : pinchSubring A B m) ∈ P := by
    change y ∈ Submodule.span B (algebraMap A B '' (m : Set A)) at hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      intro z hz
      have hf : f a ∈ P := show a ∈ P.comap f from hP.symm ▸ ha
      exact Ideal.mul_mem_right (⟨z, 0, by simpa using hz⟩ : pinchSubring A B m) P hf
    | zero =>
      intro z hz
      convert P.zero_mem using 1
      exact Subtype.ext (zero_mul z)
    | add a b _ _ ha hb =>
      intro z hz
      convert P.add_mem (ha z hz) (hb z hz) using 1
      exact Subtype.ext (add_mul a b z)
    | smul a b _ ih =>
      intro z hz
      convert ih (a * z) (I.mul_mem_left a hz) using 1
      exact Subtype.ext (show a * b * z = b * (a * z) by ring)
  exact (hp.mem_or_mem (show x * x ∈ P from aux x.val hx x.val hx)).elim id id
