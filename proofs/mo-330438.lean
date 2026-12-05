import OMAStatements.S_mo_330438
import Mathlib

/-!
The bracket with 1 vanishes. The set S of elements congruent mod I to a scalar is a subalgebra
containing the generators, and every element of S has all its brackets in I; S is closed under
the bracket, so S is everything. The universal property gives f : A → R killing the generators
and brackets; its kernel contains I by minimality and equals I since every element is a scalar
mod I. So A / I is R and the induced bracket vanishes.
-/

theorem OMA.solution : type_of% @OMA.S_mo_330438.main := by
  intro R A _ _ _ P n x hfree I hxI hbrI hmin
  have h1 : ∀ b, P.bracket 1 b = 0 := by
    intro b
    have h := P.leibniz b 1 1
    simp only [mul_one, one_mul] at h
    have hb : P.bracket b 1 = 0 := by linear_combination -h
    rw [P.skew, hb, neg_zero]
  let S : Subalgebra R A :=
    { carrier := {a | ∃ r : R, a - algebraMap R A r ∈ I}
      mul_mem' := by
        rintro a b ⟨r, ha⟩ ⟨s, hb⟩
        refine ⟨r * s, ?_⟩
        have := I.add_mem (I.mul_mem_right b ha) (I.mul_mem_left (algebraMap R A r) hb)
        convert this using 1
        rw [map_mul]
        ring
      add_mem' := by
        rintro a b ⟨r, ha⟩ ⟨s, hb⟩
        refine ⟨r + s, ?_⟩
        convert I.add_mem ha hb using 1
        rw [map_add]
        ring
      algebraMap_mem' := fun r => ⟨r, by simp⟩ }
  have hmem : ∀ a, a ∈ S ↔ ∃ r : R, a - algebraMap R A r ∈ I := fun a => Iff.rfl
  have hk : ∀ a, (∃ r : R, a - algebraMap R A r ∈ I) → ∀ b, P.bracket a b ∈ I := by
    rintro a ⟨r, hr⟩ b
    have e : a = (a - algebraMap R A r) + r • (1 : A) := by
      rw [← Algebra.algebraMap_eq_smul_one]
      ring
    rw [e, P.add_left, P.smul_left, h1, smul_zero, add_zero]
    exact hbrI _ hr b
  have hall : ∀ a, ∃ r : R, a - algebraMap R A r ∈ I := by
    intro a
    refine (hmem a).1 (hfree.1 S (fun i => (hmem _).2 ⟨0, by simpa using hxI i⟩)
      (fun a ha b _ => (hmem _).2 ⟨0, by simpa using hk a ((hmem a).1 ha) b⟩) a)
  refine ⟨?_, fun a b => Ideal.Quotient.eq_zero_iff_mem.2 (hk a (hall a) b)⟩
  obtain ⟨f, ⟨hfx, hfb⟩, -⟩ := hfree.2 R (OMA.S_mo_330438.zeroPoisson R) (fun _ => 0)
  have hsurj : Function.Surjective f := fun r => ⟨algebraMap R A r, by simp⟩
  have hle : I ≤ RingHom.ker f := hmin _ (fun i => by rw [RingHom.mem_ker]; exact hfx i)
    (fun a _ b => by rw [RingHom.mem_ker]; exact hfb a b)
  have heq : I = RingHom.ker f := by
    refine le_antisymm hle (fun a ha => ?_)
    obtain ⟨r, hr⟩ := hall a
    have h2 := hle hr
    rw [RingHom.mem_ker] at ha h2
    rw [map_sub, AlgHom.commutes, ha, Algebra.algebraMap_self_apply, zero_sub,
      neg_eq_zero] at h2
    rw [h2, map_zero, sub_zero] at hr
    exact hr
  exact ⟨(Ideal.quotientEquivAlgOfEq R heq).trans (Ideal.quotientKerAlgEquivOfSurjective hsurj)⟩
