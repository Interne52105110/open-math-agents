import OMAStatements.S_mo_429107
import Mathlib

/-!
Build the stabilizer by composing membership equivalences. The action preserves all subring operations.
-/

theorem OMA.solution : type_of% @OMA.S_mo_429107.main := by
  intro G B _ _ _ n
  let D : Subgroup G :=
    { carrier := {s | ∀ b : B, s • b ∈ n ↔ b ∈ n}
      one_mem' := fun b => by rw [one_smul]
      mul_mem' := fun {s t} hs ht b => by rw [mul_smul, hs (t • b), ht b]
      inv_mem' := fun {s} hs b => by
        simpa using (hs (s⁻¹ • b)).symm }
  let S : Subring B :=
    { carrier := {b | ∀ s ∈ D, s • b = b}
      one_mem' := fun s _ => smul_one s
      zero_mem' := fun s _ => smul_zero s
      add_mem' := fun ha hb s hs => by rw [smul_add, ha s hs, hb s hs]
      mul_mem' := fun ha hb s hs => by rw [smul_mul', ha s hs, hb s hs]
      neg_mem' := fun ha s hs => by rw [smul_neg, ha s hs] }
  exact ⟨D, S, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
