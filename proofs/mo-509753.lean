import OMAStatements.S_mo_509753
import Mathlib

/-!
Expanding the power of the sum of variables shows that the coefficient is the number of
words of the given content. For a word `w` of weighted degree `n`, the quantity
`d w = ∑ i, i * w i` (in `ZMod (n + 1)`) satisfies `d (rotate k w) = d w + k`, because
the entries of `w` sum to `n = -1`. Using `d`, a family of `n + 1` elements of the
character space is the same thing as an arbitrary function on words: the family `F`
is sent to `w ↦ F (d w) w`. Comparing dimensions gives the claim.
-/

open OMA.S_mo_509753 in
theorem OMA.solution : type_of% @OMA.S_mo_509753.main := by
  intro n c h χ
  have hfin : Fintype (Word n c) := Fintype.ofFinite _
  have e1 : (∑ j : Fin (n + 1), (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) ℕ)) ^ (n + 1)
      = ∑ w : Position n → Fin (n + 1), MvPolynomial.monomial (content n w) 1 :=
    calc (∑ j : Fin (n + 1), (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) ℕ)) ^ (n + 1)
        = ∏ _i : Position n, ∑ j : Fin (n + 1),
            (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) ℕ) := by
          rw [Finset.prod_const, Finset.card_univ, ZMod.card]
      _ = ∑ w ∈ Fintype.piFinset (fun _ : Position n => (Finset.univ : Finset (Fin (n + 1)))),
            ∏ i : Position n, (MvPolynomial.X (w i) : MvPolynomial (Fin (n + 1)) ℕ) :=
          Finset.prod_univ_sum (fun _ : Position n => (Finset.univ : Finset (Fin (n + 1))))
            (fun _ j => (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) ℕ))
      _ = ∑ w : Position n → Fin (n + 1), MvPolynomial.monomial (content n w) 1 :=
          Finset.sum_congr Fintype.piFinset_univ fun w _ =>
            (MvPolynomial.monomial_sum_one Finset.univ
              fun i : Position n => Finsupp.single (w i) 1).symm
  have hA : chernCoefficient n c = Fintype.card (Word n c) := by
    show MvPolynomial.coeff c
      ((∑ j : Fin (n + 1), (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) ℕ)) ^ (n + 1))
        = Fintype.card (Word n c)
    rw [e1, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [← Finset.card_filter]
    exact (Fintype.card_of_subtype _ fun w =>
      Finset.mem_filter.trans (and_iff_right (Finset.mem_univ w))).symm
  have hsum : ∀ w : Word n c, ∑ i : Position n, (w.val i).val = n := by
    intro w
    have hc : ∀ j : Fin (n + 1),
        c j = ∑ i : Position n, if w.val i = j then 1 else 0 := fun j => by
      refine (DFunLike.congr_fun w.property j).symm.trans ?_
      show (∑ i : Position n, Finsupp.single (w.val i) (1 : ℕ)) j = _
      rw [Finsupp.finsetSum_apply]
      exact Finset.sum_congr rfl fun i _ => Finsupp.single_apply
    refine Eq.trans (Eq.symm ?_) h
    calc ∑ j : Fin (n + 1), j.val * c j
        = ∑ j : Fin (n + 1), ∑ i : Position n, j.val * (if w.val i = j then 1 else 0) :=
          Finset.sum_congr rfl fun j _ => by rw [hc j, Finset.mul_sum]
      _ = ∑ i : Position n, ∑ j : Fin (n + 1), j.val * (if w.val i = j then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ i : Position n, (w.val i).val := Finset.sum_congr rfl fun i _ => by
          rw [Finset.sum_eq_single (w.val i)
            (fun j _ hj => by rw [if_neg (Ne.symm hj), mul_zero])
            (fun hn => absurd (Finset.mem_univ _) hn), if_pos rfl, mul_one]
  have hrot0 : ∀ w : Word n c, rotate n c 0 w = w := fun w =>
    Subtype.ext (funext fun i => by
      show w.val (i + 0) = w.val i
      rw [add_zero])
  have hrr : ∀ (k m : Position n) (w : Word n c),
      rotate n c k (rotate n c m w) = rotate n c (m + k) w := fun k m w =>
    Subtype.ext (funext fun i => by
      show w.val (i + k + m) = w.val (i + (m + k))
      rw [add_assoc, add_comm k m])
  have hχ0 : characterValue χ 0 = 1 := by
    show ((χ (Multiplicative.ofAdd (0 : Position n)) : ℂˣ) : ℂ) = 1
    rw [ofAdd_zero, map_one, Units.val_one]
  have hχa : ∀ a b : Position n,
      characterValue χ (a + b) = characterValue χ a * characterValue χ b := fun a b => by
    show ((χ (Multiplicative.ofAdd (a + b)) : ℂˣ) : ℂ)
      = ((χ (Multiplicative.ofAdd a) : ℂˣ) : ℂ) * ((χ (Multiplicative.ofAdd b) : ℂˣ) : ℂ)
    rw [ofAdd_add, map_mul, Units.val_mul]
  obtain ⟨d, hd⟩ : ∃ d : Word n c → Position n,
      ∀ (k : Position n) (w : Word n c), d (rotate n c k w) = d w + k := by
    refine ⟨fun w => ∑ i : Position n, i * (((w.val i).val : ℕ) : Position n), fun k w => ?_⟩
    show ∑ i : Position n, i * (((w.val (i + k)).val : ℕ) : Position n)
      = ∑ i : Position n, i * (((w.val i).val : ℕ) : Position n) + k
    have hn0 : ((n : ℕ) : Position n) + 1 = 0 := by
      have h0 := ZMod.natCast_self (n + 1)
      rw [Nat.cast_add, Nat.cast_one] at h0
      exact h0
    have hn1 : ∑ i : Position n, (((w.val i).val : ℕ) : Position n) = -1 := by
      rw [← Nat.cast_sum, hsum w]
      exact eq_neg_of_add_eq_zero_left hn0
    have hre := Equiv.sum_comp (Equiv.addRight k)
      (fun i : Position n => (i - k) * (((w.val i).val : ℕ) : Position n))
    calc ∑ i : Position n, i * (((w.val (i + k)).val : ℕ) : Position n)
        = ∑ i : Position n, (i + k - k) * (((w.val (i + k)).val : ℕ) : Position n) :=
          Finset.sum_congr rfl fun i _ => by rw [add_sub_cancel_right]
      _ = ∑ i : Position n, (i - k) * (((w.val i).val : ℕ) : Position n) := hre
      _ = ∑ i : Position n, (i * (((w.val i).val : ℕ) : Position n)
            - k * (((w.val i).val : ℕ) : Position n)) :=
          Finset.sum_congr rfl fun i _ => sub_mul _ _ _
      _ = ∑ i : Position n, i * (((w.val i).val : ℕ) : Position n)
            - k * ∑ i : Position n, (((w.val i).val : ℕ) : Position n) := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum]
      _ = ∑ i : Position n, i * (((w.val i).val : ℕ) : Position n) + k := by
          rw [hn1]
          ring
  have hmem : ∀ (f : ↥(characterSpace n c χ)) (k : Position n) (w : Word n c),
      f.1 (rotate n c k w) = characterValue χ k * f.1 w := fun f => f.2
  have hmk : ∀ (g : Word n c → ℂ) (k : Position n),
      (fun w : Word n c => characterValue χ (d w - k) * g (rotate n c (k - d w) w))
        ∈ characterSpace n c χ := by
    intro g k
    show ∀ (m : Position n) (w : Word n c),
      characterValue χ (d (rotate n c m w) - k)
          * g (rotate n c (k - d (rotate n c m w)) (rotate n c m w))
        = characterValue χ m * (characterValue χ (d w - k) * g (rotate n c (k - d w) w))
    intro m w
    rw [hd m w, hrr, show m + (k - (d w + m)) = k - d w by ring,
      show d w + m - k = m + (d w - k) by ring, hχa, mul_assoc]
  have e : (Position n → ↥(characterSpace n c χ)) ≃ₗ[ℂ] (Word n c → ℂ) :=
    { toFun := fun F w => (F (d w)).1 w
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun g k =>
        ⟨fun w => characterValue χ (d w - k) * g (rotate n c (k - d w) w), hmk g k⟩
      left_inv := by
        intro F
        funext k
        apply Subtype.ext
        funext w
        show characterValue χ (d w - k)
            * (F (d (rotate n c (k - d w) w))).1 (rotate n c (k - d w) w) = (F k).1 w
        rw [hd, show d w + (k - d w) = k by ring, hmem, ← mul_assoc, ← hχa,
          show d w - k + (k - d w) = 0 by ring, hχ0, one_mul]
      right_inv := by
        intro g
        funext w
        show characterValue χ (d w - d w) * g (rotate n c (d w - d w) w) = g w
        rw [sub_self, hχ0, hrot0, one_mul] }
  have h1 := e.finrank_eq
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul,
    Module.finrank_fintype_fun_eq_card] at h1
  exact hA.trans h1.symm
