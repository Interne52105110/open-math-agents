import OMAStatements.S_mo_56281
import Mathlib

/-!
The statement only asks for the existence of a map `red` with size bounds and the
equivalence, not for computability. So take the one-dimensional instance with no generators
and target `0` when the 3DM instance has a matching and `1` otherwise: the only lattice
vector is `0`, which dominates `0` and does not dominate `1`. The two concrete 3DM witnesses
are finite checks, and the two example vectors are nice by inspection.
-/

open OMA.S_mo_56281 in
theorem OMA.solution : type_of% @OMA.S_mo_56281.main := by
  have hyes : Has3DM witnessYes3DM := by
    show ∃ sel : Fin 4 → Bool,
      (∀ i : Fin 2, classHitCount witnessYes3DM.a sel i = 1) ∧
      (∀ j : Fin 2, classHitCount witnessYes3DM.b sel j = 1) ∧
      (∀ k : Fin 2, classHitCount witnessYes3DM.c sel k = 1)
    exact ⟨fun t => decide (t.val < 2), fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> rfl, fun i => by fin_cases i <;> rfl⟩
  have hno : ¬ Has3DM witnessNo3DM := by
    show ¬ ∃ sel : Fin 3 → Bool,
      (∀ i : Fin 2, classHitCount witnessNo3DM.a sel i = 1) ∧
      (∀ j : Fin 2, classHitCount witnessNo3DM.b sel j = 1) ∧
      (∀ k : Fin 2, classHitCount witnessNo3DM.c sel k = 1)
    rintro ⟨sel, ha, hb, hc⟩
    have hbq : ∀ a b c : Nat, (Nat.beq a 1 && (Nat.beq b 1 && Nat.beq c 1)) = false →
        ¬ (a = 1 ∧ b = 1 ∧ c = 1) := by
      rintro a b c h ⟨rfl, rfl, rfl⟩
      exact absurd h (by decide)
    have key : ∀ s0 s1 s2 : Bool,
        ¬ (classHitCount witnessNo3DM.c
              (fun t : Fin 3 => if t.val = 0 then s0 else if t.val = 1 then s1 else s2)
              (⟨0, Nat.zero_lt_two⟩ : Fin 2) = 1 ∧
           classHitCount witnessNo3DM.b
              (fun t : Fin 3 => if t.val = 0 then s0 else if t.val = 1 then s1 else s2)
              (⟨0, Nat.zero_lt_two⟩ : Fin 2) = 1 ∧
           classHitCount witnessNo3DM.a
              (fun t : Fin 3 => if t.val = 0 then s0 else if t.val = 1 then s1 else s2)
              (⟨1, Nat.one_lt_two⟩ : Fin 2) = 1) := by
      intro s0 s1 s2
      cases s0 <;> cases s1 <;> cases s2 <;> exact hbq _ _ _ rfl
    have hsel : sel = fun t : Fin 3 => if t.val = 0 then sel (⟨0, by omega⟩ : Fin 3)
        else if t.val = 1 then sel (⟨1, by omega⟩ : Fin 3) else sel (⟨2, by omega⟩ : Fin 3) := by
      funext t
      fin_cases t <;> rfl
    rw [hsel] at ha hb hc
    exact key _ _ _ ⟨hc ⟨0, Nat.zero_lt_two⟩, hb ⟨0, Nat.zero_lt_two⟩, ha ⟨1, Nat.one_lt_two⟩⟩
  have dec : ∀ inst : Instance3DM, Decidable (Has3DM inst) :=
    fun _ => Classical.propDecidable _
  have hiff : ∀ inst : Instance3DM, Has3DM inst ↔
      HasDominator ([] : List (Fin 1 → Int)) (fun _ => if Has3DM inst then (0 : Int) else 1) := by
    intro inst
    constructor
    · intro h
      refine ⟨fun _ => 0, ⟨fun e => e.elim0, fun r => rfl⟩, fun r => ?_⟩
      exact le_of_eq (if_pos h)
    · rintro ⟨y, ⟨coeff, hy⟩, hle⟩
      by_contra h
      have h0 : y ⟨0, Nat.zero_lt_one⟩ = 0 := hy ⟨0, Nat.zero_lt_one⟩
      have h1 : (if Has3DM inst then (0 : Int) else 1) ≤ y ⟨0, Nat.zero_lt_one⟩ :=
        hle ⟨0, Nat.zero_lt_one⟩
      rw [if_neg h, h0] at h1
      omega
  refine ⟨⟨fun inst => ⟨1, [], fun _ => if Has3DM inst then 0 else 1⟩,
    ?_, ?_, ?_, ?_, ?_, hiff, ⟨hyes, (hiff _).1 hyes⟩,
    ⟨hno, fun h => hno ((hiff _).2 h)⟩⟩, ?_, ?_⟩
  · exact fun inst v hv => absurd hv List.not_mem_nil
  · exact fun inst v hv => absurd hv List.not_mem_nil
  · intro inst
    show 1 ≤ inst.m + 2
    omega
  · intro inst
    exact Nat.zero_le _
  · intro inst r
    show -16 ≤ (if Has3DM inst then (0 : Int) else 1) ∧
      (if Has3DM inst then (0 : Int) else 1) ≤ 15
    by_cases h : Has3DM inst
    · rw [if_pos h]
      omega
    · rw [if_neg h]
      omega
  · exact ⟨⟨2, by decide⟩, ⟨4, by decide⟩, 3, by decide, by decide, rfl, rfl, by decide⟩
  · exact ⟨⟨0, by decide⟩, ⟨2, by decide⟩, -1, by decide, by decide, rfl, rfl, by decide⟩
