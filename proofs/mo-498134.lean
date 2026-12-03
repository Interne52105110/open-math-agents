import OMAStatements.S_mo_498134
import Mathlib

/-!
`twice` is injective, so `evenCoeff t (twice a) = t a`. The direction (<-) then follows by
summing the hypothesis over the squares of an SOS witness. For (->), twist `f` by the sign
characters `a ↦ ∏ i, (±1) ^ a_i` indexed by `ε : Fin d → Bool`; summing the squares over all
`ε` kills the odd coefficients and multiplies the even ones by `2 ^ d`, so
`t a = 2 ^ d * squareCoeff f (twice a)` is SOS, and the hypothesis gives the claim.
-/

open OMA.S_mo_498134 in
theorem OMA.solution : type_of% @OMA.S_mo_498134.main := by
  intro d n q
  have hinj : ∀ a b : Exponent d n, twice a = twice b → a = b := by
    intro a b h
    apply Subtype.ext
    funext i
    apply Fin.ext
    have h2 := congrArg (fun x : Exponent d (2 * n) => (x.val i).val) h
    change 2 * (a.val i).val = 2 * (b.val i).val at h2
    omega
  have hEven : ∀ (t : Exponent d n → ℝ) (a : Exponent d n), evenCoeff t (twice a) = t a := by
    intro t a
    unfold evenCoeff
    rw [Finset.sum_eq_single a]
    · rw [if_pos rfl]
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (hinj b a h)
    · intro h
      exact absurd (Finset.mem_univ a) h
  constructor
  · intro H f
    have hsgn : ∀ m : Fin d → ℕ, ∑ ε : Fin d → Bool, ∏ i, (if ε i then (-1:ℝ) else 1) ^ m i
        = ∏ i, ((-1:ℝ) ^ m i + 1) := by
      intro m
      have h1 : ∀ i ∈ Finset.univ, ((-1:ℝ) ^ m i + 1)
          = ∑ b : Bool, (if b then (-1:ℝ) else 1) ^ m i := by
        intro i _
        rw [Fintype.sum_bool]
        simp
      rw [Finset.prod_congr rfl h1]
      exact (Fintype.prod_sum (fun i (b : Bool) => (if b then (-1:ℝ) else 1) ^ m i)).symm
    have hprodE : ∀ m : Fin d → ℕ, (∀ i, Even (m i)) → ∏ i, ((-1:ℝ) ^ m i + 1) = 2 ^ d := by
      intro m hm
      have h1 : ∀ i ∈ Finset.univ, ((-1:ℝ) ^ m i + 1) = 2 := by
        intro i _
        rw [(hm i).neg_one_pow, one_add_one_eq_two]
      rw [Finset.prod_congr rfl h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hsq : ∀ (ε : Fin d → Bool) (c : Exponent d (2 * n)),
        squareCoeff (fun a => (∏ i, (if ε i then (-1:ℝ) else 1) ^ (a.val i).val) * f a) c
          = (∏ i, (if ε i then (-1:ℝ) else 1) ^ (c.val i).val) * squareCoeff f c := by
      intro ε c
      simp only [squareCoeff]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      split_ifs with h
      · have h3 : (∏ i, (if ε i then (-1:ℝ) else 1) ^ (c.val i).val)
            = (∏ i, (if ε i then (-1:ℝ) else 1) ^ (a.val i).val)
              * ∏ i, (if ε i then (-1:ℝ) else 1) ^ (b.val i).val := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl (fun i _ => ?_)
          rw [← pow_add, h i]
        rw [h3]
        ring
      · rw [mul_zero]
    have hstar : ∀ c : Exponent d (2 * n), ∑ ε : Fin d → Bool,
        squareCoeff (fun a => (∏ i, (if ε i then (-1:ℝ) else 1) ^ (a.val i).val) * f a) c
          = (∏ i, ((-1:ℝ) ^ (c.val i).val + 1)) * squareCoeff f c := by
      intro c
      rw [Finset.sum_congr rfl (fun ε _ => hsq ε c), ← Finset.sum_mul]
      congr 1
      exact hsgn (fun i => (c.val i).val)
    have hEC : ∀ c : Exponent d (2 * n),
        evenCoeff (fun a => (2:ℝ) ^ d * squareCoeff f (twice a)) c
          = ∑ ε : Fin d → Bool,
            squareCoeff (fun a => (∏ i, (if ε i then (-1:ℝ) else 1) ^ (a.val i).val) * f a) c := by
      intro c
      rw [hstar]
      by_cases hc : ∀ i, Even (c.val i).val
      · have hbound : ∀ i, (c.val i).val / 2 < n + 1 := by
          intro i
          have h1 := (c.val i).isLt
          omega
        have hsum : ∑ i, (c.val i).val / 2 = n := by
          have h2 : 2 * ∑ i, (c.val i).val / 2 = 2 * n := by
            rw [Finset.mul_sum]
            refine (Finset.sum_congr rfl (fun i _ => ?_)).trans c.property
            obtain ⟨r, hr⟩ := hc i
            omega
          omega
        obtain ⟨a0, hca⟩ : ∃ a0 : Exponent d n, twice a0 = c := by
          refine ⟨⟨fun i => ⟨(c.val i).val / 2, hbound i⟩, hsum⟩, ?_⟩
          apply Subtype.ext
          funext i
          apply Fin.ext
          obtain ⟨r, hr⟩ := hc i
          show 2 * ((c.val i).val / 2) = (c.val i).val
          omega
        have e1 : evenCoeff (fun a => (2:ℝ) ^ d * squareCoeff f (twice a)) c
            = (2:ℝ) ^ d * squareCoeff f c := by
          rw [← hca]
          exact hEven _ a0
        have e2 : ∏ i, ((-1:ℝ) ^ (c.val i).val + 1) = 2 ^ d :=
          hprodE (fun i => (c.val i).val) hc
        rw [e1, e2]
      · rw [not_forall] at hc
        obtain ⟨i, hi⟩ := hc
        rw [Nat.not_even_iff_odd] at hi
        have e1 : evenCoeff (fun a => (2:ℝ) ^ d * squareCoeff f (twice a)) c = 0 := by
          unfold evenCoeff
          refine Finset.sum_eq_zero (fun a _ => ?_)
          rw [if_neg]
          intro h
          apply Nat.not_even_iff_odd.mpr hi
          rw [← h]
          exact ⟨(a.val i).val, by
            show 2 * (a.val i).val = (a.val i).val + (a.val i).val
            omega⟩
        have e2 : ∏ i, ((-1:ℝ) ^ (c.val i).val + 1) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi.neg_one_pow]; exact neg_add_cancel 1)
        rw [e1, e2, zero_mul]
    have hS : IsSOS (fun a => (2:ℝ) ^ d * squareCoeff f (twice a)) := by
      refine ⟨Fintype.card (Fin d → Bool), fun j => (fun a =>
        (∏ i, (if ((Fintype.equivFin (Fin d → Bool)).symm j) i then (-1:ℝ) else 1)
          ^ (a.val i).val) * f a), fun c => ?_⟩
      rw [hEC c]
      exact (Equiv.sum_comp (Fintype.equivFin (Fin d → Bool)).symm (fun ε => squareCoeff
        (fun a => (∏ i, (if ε i then (-1:ℝ) else 1) ^ (a.val i).val) * f a) c)).symm
    have h0 : 0 ≤ ∑ a, q a * ((2:ℝ) ^ d * squareCoeff f (twice a)) := H _ hS
    have h1 : ∑ a, q a * ((2:ℝ) ^ d * squareCoeff f (twice a))
        = 2 ^ d * ∑ a, q a * squareCoeff f (twice a) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun a _ => by ring)
    rw [h1] at h0
    by_contra hneg
    rw [not_le] at hneg
    have h2 := mul_neg_of_pos_of_neg (by positivity : (0:ℝ) < 2 ^ d) hneg
    linarith
  · intro H t ⟨k, f, hf⟩
    have h1 : ∑ a, q a * t a = ∑ i, ∑ a, q a * squareCoeff (f i) (twice a) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← Finset.mul_sum, ← hf, hEven]
    rw [h1]
    exact Finset.sum_nonneg (fun i _ => H (f i))
