import OMAStatements.S_mo_261940
import Mathlib

/-!
Take `N = (Z/3)^m` (written multiplicatively) and let `G` be the holomorph `N ⋊ Aut N`.  The
subgroup `H` of the elements whose automorphism part is the identity or the inversion `z` is
normal (as `z` is central in `Aut N`), has `2 * 3^m` elements, and its centralizer is trivial:
commuting with `N` forces the automorphism part to be trivial, and commuting with `z` forces
the translation part `n` to satisfy `n⁻¹ = n`, hence `n = 1`.  Finally `GL_m(F_3)` embeds in
`Aut N`, and `|GL_m(F_3)| = ∏ (3^m - 3^i) ≥ 3^((m-1) m)`, so `|G| ≥ 3^(m m)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_261940.main := by
  have hol : ∀ (N : Type) [CommGroup N] [Finite N], (∀ n : N, n⁻¹ = n → n = 1) →
      (∃ n : N, n⁻¹ ≠ n) →
      ∃ (G : Type) (_ : Group G) (_ : Finite G) (H : Subgroup G), H.Normal ∧
        Subgroup.centralizer (H : Set G) = ⊥ ∧ Nat.card H = 2 * Nat.card N ∧
        Nat.card G = Nat.card N * Nat.card (MulAut N) := by
    intro N _ _ h2 hne
    obtain ⟨z, hz⟩ : ∃ z : MulAut N, ∀ n, z n = n⁻¹ := ⟨MulEquiv.inv N, fun n => rfl⟩
    have hzz : z * z = 1 := by
      ext n
      rw [MulAut.mul_apply, hz, hz, inv_inv, MulAut.one_apply]
    have hzc : ∀ f : MulAut N, f * z = z * f := by
      intro f
      ext n
      rw [MulAut.mul_apply, MulAut.mul_apply, hz, hz, map_inv]
    have hz1 : z ≠ 1 := by
      intro h
      obtain ⟨n, hn⟩ := hne
      apply hn
      rw [← hz, h, MulAut.one_apply]
    obtain ⟨H, hH⟩ : ∃ H : Subgroup (SemidirectProduct N (MulAut N) (MonoidHom.id _)),
        ∀ g, g ∈ H ↔ (g.right = 1 ∨ g.right = z) :=
      ⟨{ carrier := {g | g.right = 1 ∨ g.right = z}
         mul_mem' := by
           intro a b ha hb
           show (a * b).right = 1 ∨ (a * b).right = z
           rw [SemidirectProduct.mul_right]
           rcases ha with ha | ha
           · rcases hb with hb | hb
             · left
               rw [ha, hb, mul_one]
             · right
               rw [ha, hb, one_mul]
           · rcases hb with hb | hb
             · right
               rw [ha, hb, mul_one]
             · left
               rw [ha, hb, hzz]
         one_mem' := Or.inl rfl
         inv_mem' := by
           intro a ha
           show a⁻¹.right = 1 ∨ a⁻¹.right = z
           rw [SemidirectProduct.inv_right]
           rcases ha with ha | ha
           · left
             rw [ha, inv_one]
           · right
             rw [ha]
             exact inv_eq_of_mul_eq_one_right hzz }, fun g => Iff.rfl⟩
    have hnorm : H.Normal := ⟨fun n hn g => by
      rw [hH] at hn ⊢
      rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right, SemidirectProduct.inv_right]
      rcases hn with hn | hn
      · left
        rw [hn, mul_one, mul_inv_cancel]
      · right
        rw [hn, hzc, mul_inv_cancel_right]⟩
    have hcent : Subgroup.centralizer
        (H : Set (SemidirectProduct N (MulAut N) (MonoidHom.id _))) = ⊥ := by
      rw [Subgroup.eq_bot_iff_forall]
      intro g hg
      rw [Subgroup.mem_centralizer_iff] at hg
      have hr : g.right = 1 := by
        ext n
        have h1 := hg ⟨n, 1⟩ ((hH _).mpr (Or.inl rfl))
        have h4 : n * g.left = g.left * g.right n := congrArg SemidirectProduct.left h1
        rw [mul_comm] at h4
        exact (mul_left_cancel h4).symm
      have hl : g.left = 1 := by
        have h1 := hg ⟨1, z⟩ ((hH _).mpr (Or.inr rfl))
        have h4 : 1 * z g.left = g.left * g.right 1 := congrArg SemidirectProduct.left h1
        rw [one_mul, hz, map_one, mul_one] at h4
        exact h2 _ h4
      exact SemidirectProduct.ext hl hr
    have hmem : ∀ (n : N) (b : Bool),
        (⟨n, cond b z 1⟩ : SemidirectProduct N (MulAut N) (MonoidHom.id _)) ∈ H := by
      intro n b
      rw [hH]
      cases b
      · left
        rfl
      · right
        rfl
    have hbij : Function.Bijective (fun p : N × Bool =>
        (⟨⟨p.1, cond p.2 z 1⟩, hmem p.1 p.2⟩ : H)) := by
      constructor
      · rintro ⟨n1, b1⟩ ⟨n2, b2⟩ h
        have h' := congrArg Subtype.val h
        have hl : n1 = n2 := congrArg SemidirectProduct.left h'
        have hr : cond b1 z 1 = cond b2 z 1 := congrArg SemidirectProduct.right h'
        subst hl
        cases b1
        · cases b2
          · rfl
          · exact absurd hr.symm hz1
        · cases b2
          · exact absurd hr hz1
          · rfl
      · rintro ⟨g, hg⟩
        rcases (hH g).mp hg with h | h
        · refine ⟨(g.left, false), ?_⟩
          apply Subtype.ext
          exact SemidirectProduct.ext rfl h.symm
        · refine ⟨(g.left, true), ?_⟩
          apply Subtype.ext
          exact SemidirectProduct.ext rfl h.symm
    have hcardH : Nat.card H = 2 * Nat.card N := by
      rw [← Nat.card_eq_of_bijective _ hbij, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
        Fintype.card_bool, mul_comm]
    exact ⟨SemidirectProduct N (MulAut N) (MonoidHom.id _), inferInstance,
      Finite.of_equiv _ SemidirectProduct.equivProd.symm, H, hnorm, hcent, hcardH,
      SemidirectProduct.card⟩
  have harith : ∀ k : ℕ, 1 ≤ k → k + (k - 1) * k = k * k := by
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  intro m hm
  have h2 : ∀ n : Multiplicative (Fin m → ZMod 3), n⁻¹ = n → n = 1 := by
    intro n hn
    have key : ∀ x : ZMod 3, -x = x → x = 0 := by decide
    have hv : ∀ i, Multiplicative.toAdd n i = 0 := fun i =>
      key _ (congrFun (congrArg Multiplicative.toAdd hn) i)
    exact Multiplicative.toAdd.injective (funext hv)
  have hne : ∃ n : Multiplicative (Fin m → ZMod 3), n⁻¹ ≠ n := by
    refine ⟨Multiplicative.ofAdd (fun _ => 1), fun h => ?_⟩
    have h1 : (-1 : ZMod 3) = 1 := congrFun (congrArg Multiplicative.toAdd h) ⟨0, by omega⟩
    exact absurd h1 (by decide)
  obtain ⟨G, hG, hfin, H, hnorm, hcent, hcardH, hcardG⟩ :=
    hol (Multiplicative (Fin m → ZMod 3)) h2 hne
  have hN : Nat.card (Multiplicative (Fin m → ZMod 3)) = 3 ^ m := by
    rw [show Nat.card (Multiplicative (Fin m → ZMod 3)) = Nat.card (Fin m → ZMod 3) from rfl,
      Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hι : ∀ A : Matrix.GeneralLinearGroup (Fin m) (ZMod 3),
      ∃ f : MulAut (Multiplicative (Fin m → ZMod 3)), ∀ v : Fin m → ZMod 3,
        Multiplicative.toAdd (f (Multiplicative.ofAdd v)) = A.val.mulVec v := by
    intro A
    refine ⟨AddEquiv.toMultiplicative
      { toFun := fun v => A.val.mulVec v
        invFun := fun v => (A⁻¹).val.mulVec v
        left_inv := ?_
        right_inv := ?_
        map_add' := ?_ }, fun v => rfl⟩
    · intro v
      show (A⁻¹).val.mulVec (A.val.mulVec v) = v
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.one_mulVec]
    · intro v
      show A.val.mulVec ((A⁻¹).val.mulVec v) = v
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.one_mulVec]
    · intro v w
      exact Matrix.mulVec_add _ v w
  choose ι hι using hι
  have ιinj : Function.Injective ι := by
    intro A B h
    apply Units.ext
    apply Matrix.mulVec_injective
    funext v
    rw [← hι A v, ← hι B v, h]
  have hGL : 3 ^ ((m - 1) * m) ≤ Nat.card (MulAut (Multiplicative (Fin m → ZMod 3))) := by
    have hc := Matrix.card_GL_field (𝔽 := ZMod 3) m
    rw [ZMod.card] at hc
    have hinj := Nat.card_le_card_of_injective ι ιinj
    have hfac : ∀ i : Fin m, 3 ^ (m - 1) ≤ 3 ^ m - 3 ^ (i : ℕ) := by
      intro i
      have hi := i.isLt
      have a : 3 ^ (i : ℕ) ≤ 3 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have b : 3 ^ m = 3 * 3 ^ (m - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      omega
    calc 3 ^ ((m - 1) * m) = ∏ _i : Fin m, 3 ^ (m - 1) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
      _ ≤ ∏ i : Fin m, (3 ^ m - 3 ^ (i : ℕ)) :=
          Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => hfac i)
      _ = Nat.card (Matrix.GeneralLinearGroup (Fin m) (ZMod 3)) := hc.symm
      _ ≤ _ := hinj
  have hbound : 3 ^ (m * m) ≤ Nat.card G := by
    rw [hcardG, hN]
    calc 3 ^ (m * m) = 3 ^ m * 3 ^ ((m - 1) * m) := by
          rw [← pow_add, harith m (by omega)]
      _ ≤ _ := Nat.mul_le_mul_left _ hGL
  have hnetop : H ≠ ⊤ := by
    intro h
    have h3 := hcardH
    rw [h, Subgroup.card_top, hcardG, hN] at h3
    have hC3 : 3 ^ 1 ≤ 3 ^ ((m - 1) * m) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_pos (by omega) (by omega))
    have hmul := Nat.mul_le_mul_left (3 ^ m) (le_trans hC3 hGL)
    have hpos : 0 < 3 ^ m := by positivity
    linarith
  exact ⟨G, hG, hfin, H, hnorm.isSubnormal, hnetop, hcent, by rw [hcardH, hN], hbound⟩
