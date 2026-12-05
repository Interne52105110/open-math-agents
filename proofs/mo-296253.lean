import OMAStatements.S_mo_296253
import Mathlib

/-!
`through` is injective, so the coefficient of `antisym k` at `through 1` is `sign 1 = 1`.
The entry of `through p` at colors `(a, b)` is `1` iff `a = b ∘ p`. Since `n < k`, `b` takes the
same value at some `i ≠ j`; multiplying `p` by `swap i j` keeps `b ∘ p` and flips the sign, so
`∑ p, sign p * entry (through p) a b = 0` and the pairing sum vanishes.
-/

open OMA.S_mo_296253 in
theorem OMA.solution : type_of% @OMA.S_mo_296253.main := by
  intro n k hnk
  have hinj : ∀ p q : Equiv.Perm (Fin k), through p = through q → p = q := by
    intro p q h
    ext x
    have h' := congrArg (fun d : Diagram k => d.val (Sum.inl x)) h
    exact congrArg Fin.val (Sum.inr_injective (a₁ := p x) (a₂ := q x) h')
  have hE : ∀ (p : Equiv.Perm (Fin k)) (a b : Fin k → Fin n),
      entry (through p) a b = if a = b ∘ p then 1 else 0 := by
    intro p a b
    have hiff : (∀ v, Sum.elim a b ((through p).val v) = Sum.elim a b v) ↔ a = b ∘ p := by
      constructor
      · intro h
        funext i
        exact (h (Sum.inl i)).symm
      · rintro rfl v
        cases v with
        | inl i => rfl
        | inr j =>
          show b (p (p.symm j)) = b j
          rw [Equiv.apply_symm_apply]
    by_cases h : a = b ∘ p
    · rw [entry, if_pos (hiff.2 h), if_pos h]
    · rw [entry, if_neg (fun h' => h (hiff.1 h')), if_neg h]
  refine ⟨?_, ?_⟩
  · have hval : (antisym k) (through 1) = 1 := by
      unfold antisym
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single 1]
      · simp
      · intro p _ hp
        exact Finsupp.single_eq_of_ne' fun h => hp (hinj p 1 h)
      · intro h
        exact absurd (Finset.mem_univ 1) h
    intro h0
    rw [h0, Finsupp.coe_zero, Pi.zero_apply] at hval
    exact zero_ne_one hval
  · intro e
    have hsum : (antisym k).sum (fun d c => c * pairing n d e)
        = ∑ p : Equiv.Perm (Fin k), ((Equiv.Perm.sign p : ℤ) : ℚ) * pairing n (through p) e := by
      unfold antisym
      rw [← Finsupp.sum_finsetSum_index]
      · exact Finset.sum_congr rfl fun p _ => Finsupp.sum_single_index (zero_mul _)
      · intro _
        exact zero_mul _
      · intro _ _ _
        exact add_mul _ _ _
    have inner : ∀ a b : Fin k → Fin n,
        ∑ p : Equiv.Perm (Fin k), ((Equiv.Perm.sign p : ℤ) : ℚ) * entry (through p) a b = 0 := by
      intro a b
      obtain ⟨i, j, hij, hb⟩ := Fintype.exists_ne_map_eq_of_card_lt b
        (by rw [Fintype.card_fin, Fintype.card_fin]; exact hnk)
      have hbs : ∀ y, b (Equiv.swap i j y) = b y := by
        intro y
        rw [Equiv.swap_apply_def]
        split_ifs with h1 h2
        · rw [h1]
          exact hb.symm
        · rw [h2]
          exact hb
        · rfl
      have hcomp : ∀ p : Equiv.Perm (Fin k), b ∘ ⇑(Equiv.swap i j * p) = b ∘ ⇑p :=
        fun p => funext fun x => hbs (p x)
      have hF : ∀ p : Equiv.Perm (Fin k),
          ((Equiv.Perm.sign (Equiv.swap i j * p) : ℤ) : ℚ) * entry (through (Equiv.swap i j * p)) a b
            = -(((Equiv.Perm.sign p : ℤ) : ℚ) * entry (through p) a b) := by
        intro p
        rw [hE, hE, hcomp p, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij]
        push_cast
        ring
      have h2 : ∑ p : Equiv.Perm (Fin k), ((Equiv.Perm.sign p : ℤ) : ℚ) * entry (through p) a b
          = ∑ p : Equiv.Perm (Fin k), ((Equiv.Perm.sign (Equiv.swap i j * p) : ℤ) : ℚ)
              * entry (through (Equiv.swap i j * p)) a b :=
        (Equiv.sum_comp (Equiv.mulLeft (Equiv.swap i j))
          (fun p => ((Equiv.Perm.sign p : ℤ) : ℚ) * entry (through p) a b)).symm
      rw [Finset.sum_congr rfl fun p _ => hF p, Finset.sum_neg_distrib] at h2
      linarith
    have hre : ∑ p : Equiv.Perm (Fin k), ((Equiv.Perm.sign p : ℤ) : ℚ) * pairing n (through p) e
        = ∑ a : Fin k → Fin n, ∑ b : Fin k → Fin n,
            (∑ p : Equiv.Perm (Fin k), ((Equiv.Perm.sign p : ℤ) : ℚ) * entry (through p) a b)
              * entry e b a := by
      simp only [pairing, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ => Finset.sum_comm)
    rw [hsum, hre]
    exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by rw [inner a b, zero_mul]
