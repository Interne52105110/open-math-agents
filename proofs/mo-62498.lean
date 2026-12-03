import OMAStatements.S_mo_62498
import Mathlib

/-!
The length of `samples xs k a` is `xs.length.choose k` by Pascal's rule. A polynomial has an
irreducible factor from `F` iff it is not coprime to `M = ∏ F`, and coprimality to `M` depends only
on the class modulo `M`. An induction on the list then shows that the number of hits equals
`countHits` whenever the running sum and the residue agree modulo `M`.
-/

open Polynomial in
open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_62498.main := by
  intro lo hi d w F hF M powers choices
  have s_nil0 : ∀ a, OMA.S_mo_62498.samples [] 0 a = [a] := fun _ => rfl
  have s_nils : ∀ k a, OMA.S_mo_62498.samples [] (k + 1) a = [] := fun _ _ => rfl
  have s_cons0 : ∀ x xs a, OMA.S_mo_62498.samples (x :: xs) 0 a =
      OMA.S_mo_62498.samples xs 0 a := fun _ _ _ => rfl
  have s_conss : ∀ x xs k a, OMA.S_mo_62498.samples (x :: xs) (k + 1) a =
      OMA.S_mo_62498.samples xs (k + 1) a ++ OMA.S_mo_62498.samples xs k (a + x) :=
    fun _ _ _ _ => rfl
  have c_nil : ∀ k r, OMA.S_mo_62498.countHits M [] k r =
      if k = 0 ∧ ¬ IsCoprime M r then 1 else 0 := fun _ _ => rfl
  have c_cons0 : ∀ x tail r, OMA.S_mo_62498.countHits M (x :: tail) 0 r =
      OMA.S_mo_62498.countHits M tail 0 r := fun _ _ _ => rfl
  have c_conss : ∀ x tail k r, OMA.S_mo_62498.countHits M (x :: tail) (k + 1) r =
      OMA.S_mo_62498.countHits M tail (k + 1) r +
        OMA.S_mo_62498.countHits M tail k ((r + x) %ₘ M) := fun _ _ _ _ => rfl
  have L1 : ∀ xs k a, (OMA.S_mo_62498.samples xs k a).length = xs.length.choose k := by
    intro xs
    induction xs with
    | nil =>
      intro k a
      cases k with
      | zero => rw [s_nil0]; rfl
      | succ k => rw [s_nils]; rfl
    | cons x xs ih =>
      intro k a
      cases k with
      | zero => rw [s_cons0, ih, Nat.choose_zero_right, Nat.choose_zero_right]
      | succ k =>
        rw [s_conss, List.length_append, ih, ih, List.length_cons, Nat.choose_succ_succ,
          add_comm]
  have L2 : ∀ a : OMA.S_mo_62498.BinaryPoly, (∃ q ∈ F, q ∣ a) ↔ ¬ IsCoprime M a := by
    intro a
    rw [IsCoprime.prod_left_iff]
    constructor
    · rintro ⟨q, hq, hqa⟩ h
      exact ((((hF q).1 hq).1.coprime_iff_not_dvd).1 (h q hq)) hqa
    · intro h
      by_contra h'
      apply h
      intro q hq
      exact (((hF q).1 hq).1.coprime_iff_not_dvd).2 (fun hd => h' ⟨q, hq, hd⟩)
  have L3 : ∀ a r : OMA.S_mo_62498.BinaryPoly, M ∣ a - r → (IsCoprime M a ↔ IsCoprime M r) := by
    intro a r h
    obtain ⟨c, hc⟩ := h
    have : a = r + M * c := by rw [← hc]; ring
    rw [this, IsCoprime.add_mul_left_right_iff]
  have L4 : ∀ p : OMA.S_mo_62498.BinaryPoly, M ∣ p - p %ₘ M := by
    intro p
    refine ⟨p /ₘ M, ?_⟩
    have := modByMonic_add_div p M
    linear_combination -this
  have L5 : ∀ xs k (a r : OMA.S_mo_62498.BinaryPoly), M ∣ a - r →
      ((OMA.S_mo_62498.samples xs k a).filter (fun p => decide (∃ q ∈ F, q ∣ p))).length =
        OMA.S_mo_62498.countHits M xs k r := by
    intro xs
    induction xs with
    | nil =>
      intro k a r h
      cases k with
      | zero =>
        rw [s_nil0, c_nil, List.filter_cons, List.filter_nil]
        by_cases ha : ∃ q ∈ F, q ∣ a
        · have hr : ¬ IsCoprime M r := by
            rw [← L3 a r h]
            exact (L2 a).1 ha
          have hc : (0 = 0 ∧ ¬ IsCoprime M r) := ⟨rfl, hr⟩
          rw [if_pos (decide_eq_true ha), if_pos hc]
          rfl
        · have hc : ¬ (0 = 0 ∧ ¬ IsCoprime M r) := by
            rintro ⟨-, hr⟩
            rw [← L3 a r h] at hr
            exact ha ((L2 a).2 hr)
          rw [if_neg (by simpa using ha), if_neg hc]
          rfl
      | succ k =>
        rw [s_nils, c_nil, if_neg (fun h' => Nat.succ_ne_zero k h'.1)]
        rfl
    | cons x xs ih =>
      intro k a r h
      cases k with
      | zero => rw [s_cons0, c_cons0, ih 0 a r h]
      | succ k =>
        rw [s_conss, c_conss, List.filter_append, List.length_append, ih (k + 1) a r h,
          ih k (a + x) ((r + x) %ₘ M)]
        have e : a + x - (r + x) %ₘ M = (a - r) + ((r + x) - (r + x) %ₘ M) := by ring
        rw [e]
        exact dvd_add h (L4 (r + x))
  refine ⟨?_, ?_⟩
  · show (OMA.S_mo_62498.samples powers w (X ^ d)).length = d.choose w
    rw [L1]
    simp [powers]
  · show (((OMA.S_mo_62498.samples powers w (X ^ d)).filter
        (fun p => decide (∃ q ∈ F, q ∣ p))).length : ℚ) / (d.choose w : ℚ) = _
    rw [L5 powers w (X ^ d) ((X ^ d) %ₘ M) (L4 _)]
