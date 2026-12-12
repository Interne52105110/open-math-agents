import OMAStatements.S_mo_470479
import Mathlib

/-!
Part 1: explicit computation with `t = y / x`.
Part 2: an element `b` separating all homomorphisms of `S` exists (one avoids finitely many
bad scalars of the infinite field `k`); the values `φ b` are then distinct roots of one monic
polynomial of degree `≤ d`.
Part 3: root counting and `separable_prod_X_sub_C_iff`.
Part 4: `separable_X_pow_sub_C` and primitive roots of unity.
-/

open OMA.S_mo_470479 in
theorem OMA.solution : type_of% @OMA.S_mo_470479.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ h2
    refine ⟨fun t => ?_, fun p hp hp0 => ?_, fun t => ?_, ?_⟩
    · simp only [nodalCubic, nodalNorm]
      ring
    · obtain ⟨x, y⟩ := p
      simp only [nodalCubic] at hp
      have hx : x ≠ 0 := by
        rintro rfl
        apply hp0
        have : y ^ 2 = 0 := by rw [hp]; ring
        rw [pow_eq_zero_iff two_ne_zero] at this
        rw [this]
      have ht2 : (y / x) ^ 2 = x + 1 := by
        rw [div_pow, hp, mul_div_cancel_left₀ _ (pow_ne_zero 2 hx)]
      refine ⟨y / x, ?_, ?_⟩
      · simp only [nodalNorm]
        rw [ht2, add_sub_cancel_right, div_mul_cancel₀ y hx]
      · intro s hs
        simp only [nodalNorm, Prod.mk.injEq] at hs
        obtain ⟨h1, h2⟩ := hs
        rw [h1] at h2
        exact eq_div_of_mul_eq hx h2
    · simp only [nodalNorm, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, -⟩
        have : (t - 1) * (t + 1) = 0 := by linear_combination h1
        rcases mul_eq_zero.mp this with h | h
        · left
          linear_combination h
        · right
          linear_combination h
      · rintro (rfl | rfl) <;> norm_num
    · intro h
      apply h2
      linear_combination h
  · intro k A B Ω _ _ _ _ _ ι sB sΩ d hmon S hsB hι
    classical
    have hsep : ∀ P : Finset ((B →+* Ω) × (B →+* Ω)),
        (∀ p ∈ P, p.1 ≠ p.2 ∧ p.1.comp sB = sΩ ∧ p.2.comp sB = sΩ) →
        ∃ b : B, ∀ p ∈ P, p.1 b ≠ p.2 b := by
      intro P
      induction P using Finset.induction_on with
      | empty => exact fun _ => ⟨0, fun p hp => by simp at hp⟩
      | insert p0 P _ ih =>
        intro hP
        obtain ⟨b, hb⟩ := ih (fun p hp => hP p (Finset.mem_insert_of_mem hp))
        obtain ⟨y, hy⟩ := DFunLike.ne_iff.mp (hP p0 (Finset.mem_insert_self _ _)).1
        have hval : ∀ p ∈ insert p0 P, ∀ l : k,
            p.1 (b + sB l * y) - p.2 (b + sB l * y) =
              (p.1 b - p.2 b) + sΩ l * (p.1 y - p.2 y) := by
          intro p hp l
          obtain ⟨_, h1, h2⟩ := hP p hp
          have e1 : p.1 (sB l) = sΩ l := RingHom.congr_fun h1 l
          have e2 : p.2 (sB l) = sΩ l := RingHom.congr_fun h2 l
          rw [map_add, map_add, map_mul, map_mul, e1, e2]
          ring
        have hns : ∀ p ∈ insert p0 P, p.1 b - p.2 b ≠ 0 ∨ p.1 y - p.2 y ≠ 0 := by
          intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hp'
          · exact Or.inr (sub_ne_zero.mpr hy)
          · exact Or.inl (sub_ne_zero.mpr (hb p hp'))
        have hfin : {l : k | ∃ p ∈ insert p0 P,
            (p.1 b - p.2 b) + sΩ l * (p.1 y - p.2 y) = 0}.Finite := by
          refine Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet (insert p0 P))
            (t := fun p => {l : k | (p.1 b - p.2 b) + sΩ l * (p.1 y - p.2 y) = 0})
            fun p hp => Set.Subsingleton.finite ?_) ?_
          · intro l1 h1 l2 h2
            have h1' : (p.1 b - p.2 b) + sΩ l1 * (p.1 y - p.2 y) = 0 := h1
            have h2' : (p.1 b - p.2 b) + sΩ l2 * (p.1 y - p.2 y) = 0 := h2
            apply sΩ.injective
            have h3 : (sΩ l1 - sΩ l2) * (p.1 y - p.2 y) = 0 := by linear_combination h1' - h2'
            rcases mul_eq_zero.mp h3 with h4 | h4
            · exact sub_eq_zero.mp h4
            · exfalso
              rcases hns p (Finset.mem_coe.mp hp) with h | h
              · apply h
                linear_combination h1' - sΩ l1 * h4
              · exact h h4
          · rintro l ⟨p, hp, hl⟩
            exact Set.mem_biUnion (Finset.mem_coe.mpr hp) hl
        obtain ⟨l, hl⟩ := hfin.infinite_compl.nonempty
        refine ⟨b + sB l * y, fun p hp heq => ?_⟩
        have := hval p hp l
        apply hl ⟨p, hp, ?_⟩
        rw [← this, heq, sub_self]
    rcases S.eq_empty_or_nonempty with hS | ⟨φ0, hφ0⟩
    · rw [hS, Finset.card_empty]
      exact Nat.zero_le _
    · obtain ⟨b, hb⟩ := hsep S.offDiag (fun p hp => by
        rw [Finset.mem_offDiag] at hp
        exact ⟨hp.2.2, hsB _ hp.1, hsB _ hp.2.1⟩)
      have hinj : Set.InjOn (fun φ : B →+* Ω => φ b) S := by
        intro φ hφ ψ hψ h
        by_contra hne
        exact hb (φ, ψ) (Finset.mem_offDiag.mpr ⟨hφ, hψ, hne⟩) h
      obtain ⟨P, hPm, hPd, hP0⟩ := hmon b
      have hQm : (P.map (φ0.comp ι)).Monic := hPm.map _
      have hQ0 : P.map (φ0.comp ι) ≠ 0 := hQm.ne_zero
      have hroot : ∀ φ ∈ S, (P.map (φ0.comp ι)).eval (φ b) = 0 := by
        intro φ hφ
        rw [Polynomial.eval_map, ← hι φ hφ φ0 hφ0, ← Polynomial.hom_eval₂, hP0, map_zero]
      calc S.card = (S.image (fun φ : B →+* Ω => φ b)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (P.map (φ0.comp ι)).roots.toFinset.card := by
            apply Finset.card_le_card
            intro x hx
            obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp hx
            rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ0]
            exact hroot φ hφ
        _ ≤ (P.map (φ0.comp ι)).roots.card := Multiset.toFinset_card_le _
        _ ≤ (P.map (φ0.comp ι)).natDegree := Polynomial.card_roots' _
        _ ≤ P.natDegree := Polynomial.natDegree_map_le
        _ ≤ d := hPd
  · intro K _ _ d
    refine ⟨fun f hf hfd R hR => ?_, fun c hc r => ?_⟩
    · calc R.card ≤ f.roots.toFinset.card := by
            apply Finset.card_le_card
            intro x hx
            rw [Multiset.mem_toFinset, Polynomial.mem_roots hf]
            exact hR x hx
        _ ≤ f.roots.card := Multiset.toFinset_card_le _
        _ ≤ f.natDegree := Polynomial.card_roots' _
        _ ≤ d := hfd
    · have h1 : (Finset.univ.image r).card = d ↔ Function.Injective r := by
        constructor
        · intro h
          have := Finset.card_image_iff.mp (h.trans (Finset.card_fin d).symm)
          exact fun x y hxy => this (by simp) (by simp) hxy
        · intro hinj
          rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      rw [h1]
      show Function.Injective r ↔
        (Polynomial.C c * ∏ i, (Polynomial.X - Polynomial.C (r i))).Separable
      rw [← Polynomial.separable_prod_X_sub_C_iff]
      have hcop : IsCoprime (Polynomial.C c)
          (∏ i, (Polynomial.X - Polynomial.C (r i))) :=
        ⟨Polynomial.C c⁻¹, 0, by
          rw [zero_mul, add_zero, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1]⟩
      constructor
      · intro h
        exact ((Polynomial.separable_C c).mpr (isUnit_iff_ne_zero.mpr hc)).mul h hcop
      · intro h
        exact h.of_mul_right
  · intro K _ _ d hd1 hd
    refine ⟨fun c hc1 => ?_, fun hd2 c hc1 => ?_⟩
    · have ha : 1 - c ^ d ≠ 0 := sub_ne_zero.mpr (Ne.symm hc1)
      refine ⟨Polynomial.separable_X_pow_sub_C _ hd ha, fun u ζ hu hζ hprim => ?_⟩
      have hpr : IsPrimitiveRoot ζ d := IsPrimitiveRoot.mk_of_lt ζ (by omega) hζ hprim
      have hu0 : u ≠ 0 := by
        rintro rfl
        rw [zero_pow (by omega)] at hu
        exact ha hu.symm
      have hev : ∀ x, (fermatSlice d c).eval x = x ^ d - (1 - c ^ d) := by
        intro x
        simp [fermatSlice]
      refine ⟨fun x => ?_, ?_⟩
      · rw [hev]
        constructor
        · intro hx
          have h1 : (x / u) ^ d = 1 := by
            rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hu0)]
            linear_combination hx - hu
          have : NeZero d := ⟨by omega⟩
          obtain ⟨i, hi, hζi⟩ := hpr.eq_pow_of_pow_eq_one h1
          refine ⟨⟨i, hi⟩, ?_⟩
          show x = u * ζ ^ i
          rw [hζi, mul_div_assoc', mul_div_cancel_left₀ x hu0]
        · rintro ⟨i, rfl⟩
          rw [mul_pow, ← pow_mul, mul_comm (i : ℕ) d, pow_mul, hζ, one_pow, mul_one, hu, sub_self]
      · rw [Finset.card_image_of_injective _ ?_, Finset.card_fin]
        intro i j hij
        have := mul_left_cancel₀ hu0 hij
        exact Fin.ext (hpr.pow_inj i.2 j.2 this)
    · have hc0 : fermatSlice d c = Polynomial.X ^ d := by
        simp [fermatSlice, hc1]
      rw [hc0]
      refine ⟨pow_ne_zero _ Polynomial.X_ne_zero, fun x => ?_⟩
      rw [Polynomial.eval_pow, Polynomial.eval_X]
      exact pow_eq_zero_iff (by omega)
