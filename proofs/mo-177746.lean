import OMAStatements.S_mo_177746
import Mathlib

/-!
The first column has r cells but there are only n < r blocks, so every set partition B puts two
first-column cells in the same block; the transposition of these two cells is a column permutation
fixing B. Multiplying c on the right by the transposition attached to `pull P c` is a sign-reversing
involution of the column group which leaves `v (pull P (c * a))` unchanged, so the sum vanishes.
-/

theorem OMA.solution : type_of% @OMA.S_mo_177746.main := by
  intro k n r l _ hl _ hnr v P
  obtain ⟨s, hs1, hs2⟩ : ∃ s : Fin r → OMA.S_mo_177746.Cell l,
      (∀ i, (s i).1 = i) ∧ ∀ i, (s i).2.val = 0 :=
    ⟨fun i => ⟨i, ⟨0, hl i⟩⟩, fun _ => rfl, fun _ => rfl⟩
  have hs : Function.Injective s := fun a b h =>
    (hs1 a).symm.trans ((congrArg Sigma.fst h).trans (hs1 b))
  have PH : ∀ B : OMA.S_mo_177746.Blocks l k n, ∃ i j : Fin r, i ≠ j ∧ B.val.r (s i) (s j) := by
    intro B
    by_contra h
    have hinj : Function.Injective (fun i => Quotient.mk B.val (s i)) := by
      intro i j hij
      by_contra hne
      exact h ⟨i, j, hne, Quotient.exact hij⟩
    have := Nat.card_le_card_of_injective _ hinj
    rw [Nat.card_fin, B.property.1] at this
    omega
  choose i j hij hr using PH
  obtain ⟨τ, hτ⟩ : ∃ τ : OMA.S_mo_177746.Blocks l k n → Equiv.Perm (OMA.S_mo_177746.Cell l),
      ∀ B, τ B = Equiv.swap (s (i B)) (s (j B)) := ⟨_, fun _ => rfl⟩
  have τ1 : ∀ B, τ B ∈ OMA.S_mo_177746.col (l := l) := by
    intro B
    show ∀ x, _
    intro x
    rw [hτ]
    by_cases h1 : x = s (i B)
    · rw [h1, Equiv.swap_apply_left, hs2, hs2]
    · by_cases h2 : x = s (j B)
      · rw [h2, Equiv.swap_apply_right, hs2, hs2]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have τ2 : ∀ B, Equiv.Perm.sign (τ B) = -1 := by
    intro B
    rw [hτ, Equiv.Perm.sign_swap (hs.ne (hij B))]
  have τ3 : ∀ B, τ B * τ B = 1 := by
    intro B
    rw [hτ, Equiv.swap_mul_self]
  have τ4 : ∀ B, τ B ≠ 1 := by
    intro B h
    rw [hτ, Equiv.swap_eq_one_iff] at h
    exact hij B (hs h)
  have τ5 : ∀ (B : OMA.S_mo_177746.Blocks l k n) x, B.val.r (τ B x) x := by
    intro B x
    rw [hτ]
    by_cases h1 : x = s (i B)
    · rw [h1, Equiv.swap_apply_left]
      exact B.val.iseqv.symm (hr B)
    · by_cases h2 : x = s (j B)
      · rw [h2, Equiv.swap_apply_right]
        exact hr B
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have INV : ∀ c g : Equiv.Perm (OMA.S_mo_177746.Cell l),
      OMA.S_mo_177746.pull P (c * τ (OMA.S_mo_177746.pull P c) * g) =
        OMA.S_mo_177746.pull P (c * g) := by
    intro c g
    apply Subtype.ext
    refine Setoid.ext fun x y => ?_
    have e : ∀ z, P.val.r (c (τ (OMA.S_mo_177746.pull P c) z)) (c z) :=
      τ5 (OMA.S_mo_177746.pull P c)
    show P.val.r (c (τ (OMA.S_mo_177746.pull P c) (g x))) (c (τ (OMA.S_mo_177746.pull P c) (g y)))
      ↔ P.val.r (c (g x)) (c (g y))
    constructor
    · intro h
      exact P.val.iseqv.trans (P.val.iseqv.symm (e (g x))) (P.val.iseqv.trans h (e (g y)))
    · intro h
      exact P.val.iseqv.trans (e (g x)) (P.val.iseqv.trans h (P.val.iseqv.symm (e (g y))))
  have INV1 : ∀ c : Equiv.Perm (OMA.S_mo_177746.Cell l),
      OMA.S_mo_177746.pull P (c * τ (OMA.S_mo_177746.pull P c)) = OMA.S_mo_177746.pull P c := by
    intro c
    have := INV c 1
    rwa [mul_one, mul_one] at this
  unfold OMA.S_mo_177746.young
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  refine Finset.sum_involution (fun c _ => (⟨c.val * τ (OMA.S_mo_177746.pull P c.val),
    mul_mem c.property (τ1 _)⟩ : ↥(OMA.S_mo_177746.col (l := l)))) ?_ ?_
    ?_ ?_
  · intro c _
    dsimp only
    rw [INV, Equiv.Perm.sign_mul, τ2, mul_neg_one, Units.val_neg, Int.cast_neg]
    ring
  · intro c _ _ h
    have h' : c.val * τ (OMA.S_mo_177746.pull P c.val) = c.val := congrArg Subtype.val h
    exact τ4 _ (mul_left_cancel (h'.trans (mul_one _).symm))
  · intro c _
    classical
    exact Finset.mem_univ _
  · intro c _
    apply Subtype.ext
    show c.val * τ (OMA.S_mo_177746.pull P c.val) *
      τ (OMA.S_mo_177746.pull P (c.val * τ (OMA.S_mo_177746.pull P c.val))) = c.val
    rw [INV1, mul_assoc, τ3, mul_one]
