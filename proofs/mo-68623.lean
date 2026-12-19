import OMAStatements.S_mo_68623
import Mathlib

/-!
Sum the valence bound after adding three times the degree.
The two chart supports miss minus one exactly in the nontrivial range,
and their intersection is empty at twist minus one.
-/

open OMA.S_mo_68623 in
theorem OMA.solution : type_of% @OMA.S_mo_68623.main := by
  have nz (a : ℤ) (ha : a ≤ -2) :
      (Submodule.Quotient.mk (Finsupp.single (-1 : ℤ) (1 : ℂ)) : H1 a) ≠ 0 := by
    intro h
    rw [Submodule.Quotient.mk_eq_zero, leftChart, rightChart, ← Finsupp.supported_union,
      Finsupp.mem_supported'] at h
    have e := h (-1) (by simp; omega)
    simp at e
  refine ⟨?_, nz _ le_rfl, ?_, ?_⟩
  · intro V _ d v hd hv h
    have hu : ∑ _i : V, 3 ≤ ∑ i, (v i + 3 * d i) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases e : d i = 0
      · have := h i e
        omega
      · omega
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hd, Finset.sum_const,
      Finset.card_univ, smul_eq_mul] at hu
    have hc : Fintype.card V ≠ 0 := by
      intro he
      have := Fintype.card_eq_zero_iff.mp he
      simp at hd
    omega
  · intro a
    constructor
    · intro h
      by_contra! e
      have u : Set.Ici (0:ℤ) ∪ Set.Iic a = Set.univ := by
        ext i
        simp
        omega
      unfold H1 leftChart rightChart at h
      rw [← Finsupp.supported_union, u, Finsupp.supported_univ,
        Submodule.Quotient.nontrivial_iff] at h
      exact h rfl
    · exact fun h => ⟨_,_,nz a h⟩
  · intro f hf
    have z (x : H0 (-1)) : x = 0 := by
      apply Subtype.ext
      apply Finsupp.ext
      intro i
      change x.val i = 0
      by_cases hi : i < 0
      · exact (Finsupp.mem_supported' ℂ x.val (s := Set.Ici 0)).mp x.property.1 i
          (by simp; omega)
      · exact (Finsupp.mem_supported' ℂ x.val (s := Set.Iic (-1))).mp x.property.2 i
          (by simp; omega)
    let y : H0 0 := ⟨Finsupp.single 0 1, Finsupp.single_mem_supported ℂ 1 (by simp),
      Finsupp.single_mem_supported ℂ 1 (by simp)⟩
    obtain ⟨⟨a,b⟩,h⟩ := hf y
    rw [z a,z b,show ((0,0) : H0 (-1) × H0 (-1)) = 0 from rfl,map_zero] at h
    have e := congrArg (fun x : H0 0 => x.val 0) h
    change (0:ℂ) = Finsupp.single (0:ℤ) (1:ℂ) 0 at e
    simp at e
