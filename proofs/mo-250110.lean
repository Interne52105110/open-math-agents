import OMAStatements.S_mo_250110
import Mathlib

/-!
In the quotient by the relation, invert the first minor. A matrix in echelon
form realizes all six coordinates there. The first variable is prime and
does not divide the relation, so localization loses no information.
-/

open MvPolynomial OMA.S_mo_250110 in
theorem OMA.solution : type_of% @OMA.S_mo_250110.main := by
  intro k _ _
  let R := MvPolynomial (Fin 6) k
  let I : Ideal R := Ideal.span {pluckerRel k}
  apply le_antisymm
  · intro p hp
    change pluckerHom k p = 0 at hp
    let q := Ideal.Quotient.mk I
    let z := q (X 0)
    let L := Localization.Away z
    let u := algebraMap (R ⧸ I) L
    let F := u.comp q
    let x : Fin 6 → L := fun i => F (X i)
    let t : L := IsLocalization.Away.invSelf z
    have ht : x 0 * t = 1 := IsLocalization.Away.mul_invSelf z
    have hr : x 0 * x 5 - x 1 * x 4 + x 2 * x 3 = 0 := by
      have h : q (pluckerRel k) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
      have he : F (pluckerRel k) = 0 := by
        change u (q _) = 0
        rw [h, map_zero]
      simpa only [pluckerRel, map_add, map_sub, map_mul] using he
    let v : Fin 2 × Fin 4 → L := fun ij =>
      if ij.1 = 0 then ![1, 0, -x 3 * t, -x 4 * t] ij.2
      else ![0, x 0, x 1, x 2] ij.2
    let G := eval₂Hom (F.comp C) v
    have he : G.comp (pluckerHom k).toRingHom = F := by
      apply MvPolynomial.ringHom_ext
      · intro r
        change G (pluckerHom k (C r)) = _
        rw [pluckerHom, aeval_C]
        exact eval₂Hom_C (F.comp C) v r
      · intro i
        change G (pluckerHom k (X i)) = x i
        fin_cases i <;> simp [pluckerHom, G, v]
        · linear_combination x 3 * ht
        · linear_combination x 4 * ht
        · linear_combination x 5 * ht - t * hr
    have hz : u (q p) = 0 := by
      change F p = 0
      rw [← he, RingHom.comp_apply]
      change G (pluckerHom k p) = 0
      rw [hp, map_zero]
    obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff (M := Submonoid.powers z)
      (S := L) (q p)).mp hz
    obtain ⟨n, hn⟩ := s.property
    rw [← hn] at hs
    have hm : (X 0 : R) ^ n * p ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_mul, map_pow]
      exact hs
    have hnd : ¬ (X 0 : R) ∣ pluckerRel k := by
      rintro ⟨a, ha⟩
      have h := congrArg (eval ![(0 : k), 1, 0, 0, 1, 0]) ha
      simp [pluckerRel] at h
    change p ∈ I
    clear hs hn
    induction n with
    | zero => simpa using hm
    | succ n ih =>
      apply ih
      rw [pow_succ', mul_assoc] at hm
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hm
      have hdiv : (X 0 : R) ∣ pluckerRel k * a := by rw [← ha]; exact dvd_mul_right _ _
      obtain ⟨b, hb⟩ := (X_dvd_mul_iff.mp hdiv).resolve_left hnd
      apply Ideal.mem_span_singleton.mpr
      refine ⟨b, mul_left_cancel₀ (X_ne_zero 0) ?_⟩
      rw [ha, hb, mul_left_comm]
  · apply Ideal.span_le.mpr
    rintro y (rfl : y = pluckerRel k)
    change pluckerHom k (pluckerRel k) = 0
    simp [pluckerHom, pluckerRel]
    ring
