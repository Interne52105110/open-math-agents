import OMAStatements.S_mo_102531
import Mathlib

/-!
The joint map to the product of quotients gives the divisibility.
Choose a nonsquare coefficient so comparison of leading terms forces
every global point to have first coordinate ±1. Locally the norm
equation gives the same alternatives modulo the maximal ideal.
-/

open OMA.S_mo_102531 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_102531.main := by
  classical
  constructor
  · intro G _ ι _ L _ φ H _
    let F : G →* (∀ i, L i ⧸ H i) := MonoidHom.pi fun i =>
      (QuotientGroup.mk' (H i)).comp (φ i)
    have h : (⨅ i, (H i).comap (φ i)) = F.ker := by
      ext x
      simp only [Subgroup.mem_iInf, Subgroup.mem_comap, MonoidHom.mem_ker, funext_iff]
      exact forall_congr' fun i => (QuotientGroup.eq_one_iff (φ i x)).symm
    rw [h, Subgroup.index_ker]
    simp only [Subgroup.index_eq_card]
    rw [← Nat.card_pi]
    exact Subgroup.card_subgroup_dvd_card F.range
  intro k _ _ h2
  obtain ⟨c, hc⟩ : ∃ c : k, ∀ x : k, x ^ 2 ≠ c := by
    by_contra! h
    have sur : Function.Surjective (fun x : k => x ^ 2) := h
    have e := (Finite.injective_iff_surjective.mpr sur) (a₁ := (1 : k)) (a₂ := -1)
      (by simp)
    exact h2 (by rw [show (2 : k) = 1 + 1 by ring, ← sub_neg_eq_add, ← e, sub_self])
  have cn : c ≠ 0 := by intro e; exact hc 0 (by simp [e])
  let d := C c * X * (X - 1)
  have xp : Prime (X - 1 : k[X]) := by simpa using prime_X_sub_C (1 : k)
  have p : (primeAtZero k).IsPrime := (Ideal.span_singleton_prime X_ne_zero).mpr prime_X
  have q : (primeAtOne k).IsPrime := (Ideal.span_singleton_prime xp.ne_zero).mpr xp
  have m0 : d ∈ primeAtZero k :=
    Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  have m1 : d ∈ primeAtOne k :=
    Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  have hd0 := (IsLocalization.AtPrime.to_map_mem_maximal_iff
    (Localization.AtPrime (primeAtZero k)) (primeAtZero k) d).mpr m0
  have hd1 := (IsLocalization.AtPrime.to_map_mem_maximal_iff
    (Localization.AtPrime (primeAtOne k)) (primeAtOne k) d).mpr m1
  refine ⟨c, cn, p, q, hd0, hd1, ?_, ?_, ?_⟩
  · intro e
    have hm : (X - 1 : k[X]) ∈ primeAtZero k := by
      rw [e]
      exact Ideal.subset_span (by simp)
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hm
    have := congrArg (eval (0 : k)) hu
    simp at this
  · intro z hz
    have lift (x : FractionRing k[X])
        (hx : ∀ (P : Ideal k[X]) [P.IsPrime], P ≠ ⊥ →
          ∃ w, atPrimeToFrac P w = x) : ∃ a : k[X], algebraMap k[X] _ a = x := by
      let f := algebraMap k[X] (FractionRing k[X])
      let I : Ideal k[X] := {
        carrier := {a | ∃ b, x * f a = f b}
        zero_mem' := ⟨0, by simp⟩
        add_mem' := by
          rintro a b ⟨u, hu⟩ ⟨v, hv⟩
          exact ⟨u+v, by rw [map_add, mul_add, hu, hv, map_add]⟩
        smul_mem' := by
          rintro a b ⟨u, hu⟩
          exact ⟨a*u, by rw [smul_eq_mul, map_mul, mul_left_comm, hu, map_mul]⟩ }
      by_cases h : I = ⊤
      · have ho : (1 : k[X]) ∈ I := by rw [h]; trivial
        obtain ⟨a, ha⟩ := ho
        rw [map_one, mul_one] at ha
        exact ⟨a, ha.symm⟩
      obtain ⟨P, hp, hi⟩ := Ideal.exists_le_maximal I h
      have pn : P ≠ ⊥ := by
        obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors k[X]) x
        have hmem : s.val ∈ P := hi (show s.val ∈ I from ⟨a, hs⟩)
        intro e
        rw [e, Ideal.mem_bot] at hmem
        exact nonZeroDivisors.ne_zero s.property hmem
      obtain ⟨w, hw⟩ := hx P pn
      obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj P.primeCompl w
      have eq := congrArg (atPrimeToFrac P) hs
      rw [map_mul, hw, AlgHom.commutes, AlgHom.commutes] at eq
      exact False.elim (s.property (hi (show s.val ∈ I from ⟨a, eq⟩)))
    obtain ⟨a, ha⟩ := lift z.x (by
      intro P _ pn
      obtain ⟨w, hw⟩ := hz P pn
      exact ⟨w.x, congrArg NormTorus.x hw⟩)
    obtain ⟨b, hb⟩ := lift z.y (by
      intro P _ pn
      obtain ⟨w, hw⟩ := hz P pn
      exact ⟨w.y, congrArg NormTorus.y hw⟩)
    have ab : a ^ 2 - d * b ^ 2 = 1 := by
      apply IsFractionRing.injective k[X] (FractionRing k[X])
      rw [map_sub, map_mul, map_pow, map_pow, map_one, ha, hb]
      exact z.norm_eq_one
    refine ⟨⟨a, b, ab⟩, ?_⟩
    have ext (u v : NormTorus d (FractionRing k[X])) (ex : u.x = v.x) (ey : u.y = v.y) :
        u = v := by
      cases u; cases v; congr
    exact ext _ _ ha hb
  · have two (P : Ideal k[X]) [P.IsPrime] : (2 : k[X]) ∉ P := by
      have u : IsUnit (2 : k[X]) := by
        simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr h2).map (C : k →+* k[X])
      exact fun h => (Ideal.IsPrime.ne_top (I := P) inferInstance) (P.eq_top_of_isUnit_mem h u)
    have idx (P : Ideal k[X]) [P.IsPrime]
        (hd : algebraMap k[X] (Localization.AtPrime P) d ∈
          IsLocalRing.maximalIdeal (Localization.AtPrime P)) :
        (localIdentityComponent d P hd).index = 2 := by
      let R := Localization.AtPrime P
      let I := IsLocalRing.maximalIdeal R
      have hi : (2 : R) ∉ I := by
        simpa only [map_ofNat] using mt (IsLocalization.AtPrime.to_map_mem_maximal_iff R P 2).mp (two P)
      rw [Subgroup.index_eq_two_iff]
      refine ⟨⟨-1, 0, by simp⟩, fun b => ?_⟩
      rw [xor_iff_iff_not]
      change b.x * (-1) + algebraMap k[X] R d * b.y * 0 - 1 ∈ I ↔ b.x - 1 ∉ I
      rw [mul_zero, add_zero, show b.x * (-1) - 1 = -(b.x + 1) by ring,
        Submodule.neg_mem_iff]
      constructor
      · intro a e
        apply hi
        convert I.sub_mem a e using 1
        ring
      · intro e
        have h : (b.x - 1) * (b.x + 1) ∈ I := by
          rw [show (b.x - 1) * (b.x + 1) = algebraMap k[X] R d * b.y ^ 2 by
            linear_combination b.norm_eq_one]
          exact Ideal.mul_mem_right _ _ hd
        exact (Ideal.IsPrime.mem_or_mem (inferInstance : I.IsPrime) h).resolve_left e
    have signs (b : NormTorus d k[X]) : b.x = 1 ∨ b.x = -1 := by
      have eq : b.x ^ 2 - d * b.y ^ 2 = 1 := b.norm_eq_one
      by_cases hy : b.y = 0
      · rw [hy, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at eq
        exact sq_eq_one_iff.mp eq
      have hd : d ≠ 0 := mul_ne_zero (mul_ne_zero (C_ne_zero.mpr cn) X_ne_zero) xp.ne_zero
      have lt : degree (1 : k[X]) < degree (d * b.y ^ 2) := by
        apply degree_lt_degree
        rw [natDegree_one, natDegree_mul hd (pow_ne_zero _ hy)]
        have hn : d.natDegree = 2 := by
          unfold d
          rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr cn) X_ne_zero) xp.ne_zero,
            natDegree_mul (C_ne_zero.mpr cn) X_ne_zero, natDegree_C, natDegree_X]
          have he : (X - 1 : k[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : k)
          rw [he]
        omega
      have e := congrArg leadingCoeff (sub_eq_iff_eq_add.mp eq)
      rw [leadingCoeff_pow, leadingCoeff_add_of_degree_lt lt, leadingCoeff_mul,
        leadingCoeff_pow] at e
      have lc : d.leadingCoeff = c := by
        have he : (X - 1 : k[X]).leadingCoeff = 1 := by simpa using leadingCoeff_X_sub_C (1 : k)
        simp [d, leadingCoeff_mul, he]
      rw [lc] at e
      exact False.elim (hc (b.x.leadingCoeff / b.y.leadingCoeff) (by
        rw [div_pow, e, mul_div_cancel_right₀ _ (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hy))]))
    let G := (localIdentityComponent d (primeAtZero k) hd0).comap
      (NormTorus.map (Algebra.ofId k[X] (Localization.AtPrime (primeAtZero k)))) ⊓
      (localIdentityComponent d (primeAtOne k) hd1).comap
      (NormTorus.map (Algebra.ofId k[X] (Localization.AtPrime (primeAtOne k))))
    have mem (b : NormTorus d k[X]) : b ∈ G ↔ b.x = 1 := by
      have test (P : Ideal k[X]) [P.IsPrime] :
          algebraMap k[X] (Localization.AtPrime P) b.x - 1 ∈
            IsLocalRing.maximalIdeal (Localization.AtPrime P) ↔ b.x = 1 := by
        rw [← map_one (algebraMap k[X] (Localization.AtPrime P)), ← map_sub,
          IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P]
        constructor
        · intro h
          rcases signs b with t | t
          · exact t
          · apply False.elim
            apply two P
            rw [t, show (-1 : k[X]) - 1 = -2 by ring] at h
            exact (Submodule.neg_mem_iff P).mp h
        · intro h
          rw [h, sub_self]
          exact P.zero_mem
      exact (and_congr (test (primeAtZero k)) (test (primeAtOne k))).trans and_self_iff
    have gi : G.index = 2 := by
      rw [Subgroup.index_eq_two_iff]
      refine ⟨⟨-1, 0, by simp⟩, fun b => ?_⟩
      rw [xor_iff_iff_not, mem, mem]
      change b.x * (-1) + algebraMap k[X] k[X] d * b.y * 0 = 1 ↔ b.x ≠ 1
      rw [mul_zero, add_zero, show b.x * (-1) = -b.x by ring]
      have ne : (-1 : k[X]) ≠ 1 := fun e => two (primeAtZero k) (by
        rw [show (2 : k[X]) = 1 - (-1) by ring, e, sub_self]
        exact Ideal.zero_mem _)
      rcases signs b with h | h <;> simp [h, ne]
    have i := idx _ hd0
    have j := idx _ hd1
    refine ⟨i, j, gi, ?_⟩
    change G.index ≠ _ * _
    rw [gi, i, j]
    decide
