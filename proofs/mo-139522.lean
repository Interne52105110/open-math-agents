import OMAStatements.S_mo_139522
import Mathlib

/-!
The pairs of automorphisms act on permutations by `move`, which is a group action. The index
type is the set of orbits, `rep` picks a representative of each orbit and `n` is the size of
the orbit. Orbit-stabiliser gives the size formula, and splitting the sum over all
permutations along the orbits gives the class equation and the summation formula.
-/

open OMA.S_mo_139522 in
theorem OMA.solution : type_of% @OMA.S_mo_139522.main := by
  classical
  intro V _ _ A B
  let act : MulAction (AutPair A B) (Equiv.Perm V) :=
    { smul := move
      one_smul := fun _ => Equiv.ext fun _ => rfl
      mul_smul := fun _ _ _ => Equiv.ext fun _ => rfl }
  have hB : Finite (B ≃g B) := Finite.of_injective (fun g : B ≃g B => g.toEquiv)
    (fun a b h => RelIso.ext (fun x => congrArg (fun e => e x) h))
  have hA : Finite (A ≃g A) := Finite.of_injective (fun g : A ≃g A => g.toEquiv)
    (fun a b h => RelIso.ext (fun x => congrArg (fun e => e x) h))
  let I := MulAction.orbitRel.Quotient (AutPair A B) (Equiv.Perm V)
  let instI : Fintype I := Fintype.ofFinite I
  let rep : I → Equiv.Perm V := fun i => Quotient.out i
  let n : I → ℕ := fun i => Nat.card (MulAction.orbit (AutPair A B) (rep i))
  have key : ∀ (M : Type) [AddCommMonoid M] (f : Equiv.Perm V → M),
      (∀ g : AutPair A B, ∀ p, f (move g p) = f p) → (∑ p, f p) = ∑ i, n i • f (rep i) := by
    intro M _ f hf
    let e := MulAction.selfEquivSigmaOrbits (AutPair A B) (Equiv.Perm V)
    rw [Fintype.sum_equiv e f (fun s => f (e.symm s))
      fun x => (congrArg f (e.symm_apply_apply x)).symm, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have h1 : ∀ x : MulAction.orbit (AutPair A B) (Quotient.out ω),
        f (e.symm ⟨ω, x⟩) = f (Quotient.out ω) := by
      rintro ⟨x, hx⟩
      obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hx
      exact hf g _
    show _ = Nat.card (MulAction.orbit (AutPair A B) (Quotient.out ω)) • f (Quotient.out ω)
    rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card]
  have part1 : ∀ p, ∃! i : I, ∃ g : AutPair A B, move g (rep i) = p := by
    intro p
    refine ⟨Quotient.mk _ p, ?_, ?_⟩
    · have h := Quotient.mk_out (s := MulAction.orbitRel (AutPair A B) (Equiv.Perm V)) p
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
      exact ⟨g⁻¹, (congrArg (g⁻¹ • ·) hg).symm.trans (inv_smul_smul g p)⟩
    · rintro i ⟨g, hg⟩
      exact (Quotient.out_eq i).symm.trans (Quotient.sound
        (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g, hg⟩))).symm
  have part2 : ∀ i : I, n i = Nat.card {p // ∃ g : AutPair A B, move g (rep i) = p} :=
    fun i => Nat.card_congr (Equiv.subtypeEquivRight fun _ => MulAction.mem_orbit_iff)
  have part3 : ∀ i : I, n i = (Nat.card (B ≃g B) * Nat.card (A ≃g A)) /
      Nat.card {g : AutPair A B // move g (rep i) = rep i} := by
    intro i
    have e1 : Nat.card {g : AutPair A B // move g (rep i) = rep i} =
        Nat.card (MulAction.stabilizer (AutPair A B) (rep i)) :=
      Nat.card_congr (Equiv.subtypeEquivRight fun g =>
        (MulAction.mem_stabilizer_iff (a := rep i) (g := g)).symm)
    have e2 : n i = (MulAction.stabilizer (AutPair A B) (rep i)).index :=
      Nat.card_congr (MulAction.orbitEquivQuotientStabilizer _ _)
    have e3 := Subgroup.card_mul_index (MulAction.stabilizer (AutPair A B) (rep i))
    have hpos : 0 < Nat.card (MulAction.stabilizer (AutPair A B) (rep i)) := Nat.card_pos
    rw [e1, e2, show Nat.card (B ≃g B) * Nat.card (A ≃g A) = _ from
      (Nat.card_prod (B ≃g B) (A ≃g A)).symm.trans e3.symm, Nat.mul_div_cancel_left _ hpos]
  have part4 : ∑ i : I, n i = (Fintype.card V).factorial := by
    have h := key ℕ (fun _ => 1) (fun _ _ => rfl)
    simp only [smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm] at h
    exact h.symm
  exact ⟨I, instI, rep, n, part1, part2, part3, part4, key⟩
