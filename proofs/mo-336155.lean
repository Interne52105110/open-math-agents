import OMAStatements.S_mo_336155
import Mathlib

/-!
Lift pointwise operations to the quotient. A nonzero class is nonzero on a large set, allowing inversion. Distinct naturals stay distinct at every sufficiently large prime.
-/

open OMA.S_mo_336155 in
theorem OMA.solution : type_of% @OMA.S_mo_336155.main := by
  intro U
  let F := (U : Filter Primes)
  let A := ∀ p : Primes, ZMod p.val
  let K := UltraFp U
  let q := mkUltra U
  have eq (a b : A) : q a = q b ↔ {p | a p = b p} ∈ F :=
    ⟨Quotient.exact, @Quotient.sound A (ultraSetoid U) a b⟩
  let un (op : ∀ p : Primes, ZMod p.val → ZMod p.val) : K → K :=
    Quotient.map (sa := ultraSetoid U) (sb := ultraSetoid U) (fun a p => op p (a p))
      (by
        intro a b h
        exact Filter.mem_of_superset (show {p | a p = b p} ∈ F from h)
          (fun p hp => congrArg (op p) hp))
  let bin (op : ∀ p : Primes, ZMod p.val → ZMod p.val → ZMod p.val) : K → K → K :=
    Quotient.map₂ (sa := ultraSetoid U) (sb := ultraSetoid U) (sc := ultraSetoid U)
      (fun a b p => op p (a p) (b p)) (by
        intro a a' ha b b' hb
        exact Filter.mem_of_superset (Filter.inter_mem
          (show {p | a p = a' p} ∈ F from ha) (show {p | b p = b' p} ∈ F from hb))
          (fun p hp => congrArg₂ (op p) hp.1 hp.2))
  let _ : Zero K := ⟨q (fun _ => 0)⟩
  let _ : One K := ⟨q (fun _ => 1)⟩
  let _ : Add K := ⟨bin (fun _ => (· + ·))⟩
  let _ : Mul K := ⟨bin (fun _ => (· * ·))⟩
  let _ : Neg K := ⟨un (fun _ => Neg.neg)⟩
  let _ : Inv K := ⟨un (fun _ => Inv.inv)⟩
  have prime (p : Primes) : Fact p.val.Prime := ⟨p.property⟩
  let fld : Field K := by
    refine Field.ofMinimalAxioms K ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact fun x y z => Quotient.inductionOn₃ x y z fun a b c =>
        congrArg q (funext fun p => add_assoc (a p) (b p) (c p))
    · exact fun x => Quotient.inductionOn x fun a =>
        congrArg q (funext fun p => zero_add (a p))
    · exact fun x => Quotient.inductionOn x fun a =>
        congrArg q (funext fun p => neg_add_cancel (a p))
    · exact fun x y z => Quotient.inductionOn₃ x y z fun a b c =>
        congrArg q (funext fun p => mul_assoc (a p) (b p) (c p))
    · exact fun x y => Quotient.inductionOn₂ x y fun a b =>
        congrArg q (funext fun p => mul_comm (a p) (b p))
    · exact fun x => Quotient.inductionOn x fun a =>
        congrArg q (funext fun p => one_mul (a p))
    · intro x
      obtain ⟨a, rfl⟩ := Quotient.exists_rep x
      intro hx
      have hn : {p | a p = 0} ∉ U := fun h => hx ((eq a (fun _ => 0)).mpr h)
      apply (eq (fun p => a p * (a p)⁻¹) (fun _ => 1)).mpr
      exact Filter.mem_of_superset (show {p | a p = 0}ᶜ ∈ F from
        Ultrafilter.compl_mem_iff_notMem.mpr hn) (fun p hp => mul_inv_cancel₀ hp)
    · exact congrArg q (funext fun p : Primes => (show (0 : ZMod p.val)⁻¹ = 0 from inv_zero))
    · exact fun x y z => Quotient.inductionOn₃ x y z fun a b c =>
        congrArg q (funext fun p => mul_add (a p) (b p) (c p))
    · refine ⟨0, 1, fun h => ?_⟩
      obtain ⟨p, hp⟩ := Filter.nonempty_of_mem ((eq (fun _ => 0) (fun _ => 1)).mp h)
      exact (show (0 : ZMod p.val) ≠ 1 from zero_ne_one) hp
  refine ⟨fld, fun _ _ => ⟨rfl, rfl⟩, ?_⟩
  have cast (n : ℕ) : (n : K) = q (fun p => (n : ZMod p.val)) := by
    induction n with
    | zero => rw [Nat.cast_zero]; exact congrArg q (funext fun _ => Nat.cast_zero.symm)
    | succ n ih =>
      rw [Nat.cast_succ, ih]
      exact congrArg q (funext fun _ => (Nat.cast_succ n).symm)
  constructor
  · intro h p hp
    have hz : (p.val : K) = 0 := by
      rw [cast]
      apply (eq _ (fun _ => 0)).mpr
      apply Filter.mem_of_superset hp
      rintro i (rfl : i = p)
      exact (ZMod.natCast_eq_zero_iff _ _).mpr dvd_rfl
    exact p.property.ne_zero (h.cast_injective (hz.trans Nat.cast_zero.symm))
  · intro hn
    constructor
    intro m n he
    rw [cast, cast] at he
    by_contra hne
    have small : {p : Primes | (m : ZMod p.val) = n}.Finite := by
      apply ((Set.finite_Iic (max m n)).preimage
        (f := fun p : Primes => p.val) Subtype.val_injective.injOn).subset
      intro p hp
      change p.val ≤ max m n
      by_contra! h
      have hv := congrArg ZMod.val (show (m : ZMod p.val) = n from hp)
      rw [ZMod.val_natCast_of_lt (lt_of_le_of_lt (le_max_left _ _) h),
        ZMod.val_natCast_of_lt (lt_of_le_of_lt (le_max_right _ _) h)] at hv
      exact hne hv
    obtain ⟨p, _, hu⟩ := Ultrafilter.eq_pure_of_finite_mem (f := U) small ((eq _ _).mp he)
    exact hn p (by rw [hu]; simp)
