import OMAStatements.S_mo_218650
import Mathlib

/-!
Bounded words are images of a finite family of vectors. Rule sets lie in the powerset of their square, and each step decreases length.
-/

open OMA.S_mo_218650 in
theorem OMA.solution : type_of% @OMA.S_mo_218650.main := by
  constructor
  · intro r m
    let W := Set.range (fun p : Σ n : Fin (m+1), List.Vector (Sym r) n.val => p.2.val)
    have hw (w : Word r) (h : w.length ≤ m) : w ∈ W :=
      ⟨⟨⟨w.length, Nat.lt_succ_of_le h⟩, ⟨w, rfl⟩⟩, rfl⟩
    have hf : W.Finite := Set.finite_range _
    let F := (hf.prod hf).toFinset.powerset
    have hP (P : DehnPres r m) : P.rules ∈ F := by
      apply Finset.mem_powerset.mpr
      intro p hp
      have hh := (P.valid p hp).2
      exact ((hf.prod hf).mem_toFinset).mpr ⟨hw _ (by omega), hw _ (by omega)⟩
    have fin : Finite (DehnPres r m) := by
      apply Finite.of_injective (fun P : DehnPres r m => (⟨P.rules, hP P⟩ : ↥F))
      rintro ⟨a, ha⟩ ⟨b, hb⟩ h
      have e : a = b := congrArg Subtype.val h
      cases e
      rfl
    refine ⟨fin, fun δ => ?_⟩
    obtain ⟨B, hB⟩ := (Set.finite_range δ).bddAbove
    exact ⟨B, fun P => hB ⟨P, rfl⟩⟩
  · intro r m P k x y h
    induction h with
    | refl => simp
    | step hs _ ih =>
      obtain ⟨u, v, p, hp, rfl, rfl⟩ := hs
      have hl := (P.valid p hp).1
      simp only [List.length_append] at ih ⊢
      omega
