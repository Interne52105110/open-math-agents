import OMAStatements.S_mo_419105
import Mathlib

/-!
Take the sentence `∀ x ∃ y, P x xor P y`, which says that `P` is neither empty nor everything.
It is preserved by embeddings: a witness of `P` and a witness of `¬ P` stay such in the bigger
structure, and every point of the bigger structure differs from one of them.
The truth of a matrix only depends on the truth values of its atoms. Hence a closed sentence has
the same value in all structures, and if `∃ y, f (P y)` holds on `Bool` with `P = (· = true)`,
witnessed by `y`, then it also holds on `Unit` with the constant predicate `y = true`. But the
chosen sentence holds on that `Bool` structure and fails on every constant predicate on `Unit`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_419105.main := by
  have inv : ∀ (V : Type) (f : OMA.S_mo_419105.Matrix V) (A B : Type) (P : A → Prop)
      (Q : B → Prop) (s : V → A) (t : V → B), (∀ v, P (s v) ↔ Q (t v)) →
      (f.holds P s ↔ f.holds Q t) := by
    intro V f A B P Q s t h
    induction f with
    | atom v => exact h v
    | top => exact Iff.rfl
    | neg f ih => exact not_congr ih
    | conj f g ihf ihg => exact and_congr ihf ihg
  obtain ⟨φ, hφ⟩ : ∃ φ : OMA.S_mo_419105.Sentence, ∀ (A : Type) (P : A → Prop),
      φ.holds P ↔ ∀ x, ∃ y, ¬ (P x ∧ P y) ∧ ¬ (¬ P x ∧ ¬ P y) :=
    ⟨.allEx (.conj (.neg (.conj (.atom false) (.atom true)))
      (.neg (.conj (.neg (.atom false)) (.neg (.atom true))))), fun A P => Iff.rfl⟩
  refine ⟨φ, ?_, ?_⟩
  · intro A B _ _ P Q i hPQ h
    rw [hφ] at h ⊢
    obtain ⟨a₀⟩ := ‹Nonempty A›
    obtain ⟨a₁, h1, h2⟩ := h a₀
    obtain ⟨u, v, hu, hv⟩ : ∃ u v, P u ∧ ¬ P v := by
      by_cases h0 : P a₀
      · exact ⟨a₀, a₁, h0, fun h3 => h1 ⟨h0, h3⟩⟩
      · exact ⟨a₁, a₀, not_not.mp fun h3 => h2 ⟨h0, h3⟩, h0⟩
    intro x
    by_cases hx : Q x
    · exact ⟨i v, fun h3 => hv ((hPQ v).mpr h3.2), fun h3 => h3.1 hx⟩
    · exact ⟨i u, fun h3 => hx h3.1, fun h3 => h3.2 ((hPQ u).mp hu)⟩
  · rintro ⟨ψ, hex, hψ⟩
    have hB : φ.holds (fun b : Bool => b = true) := by
      rw [hφ]
      intro x
      cases x
      · exact ⟨true, fun h3 => Bool.false_ne_true h3.1, fun h3 => h3.2 rfl⟩
      · exact ⟨false, fun h3 => Bool.false_ne_true h3.2, fun h3 => h3.1 rfl⟩
    have hU : ∀ c : Prop, ¬ φ.holds (fun _ : Unit => c) := by
      intro c h
      rw [hφ] at h
      obtain ⟨y, h1, h2⟩ := h ()
      by_cases hc : c
      · exact h1 ⟨hc, hc⟩
      · exact h2 ⟨hc, hc⟩
    cases ψ with
    | closed f =>
      have h1 : f.holds (fun b : Bool => b = true) Empty.elim :=
        (hψ Bool (fun b => b = true)).mp hB
      have h2 : f.holds (fun _ : Unit => True) Empty.elim :=
        (inv Empty f Bool Unit (fun b => b = true) (fun _ => True) Empty.elim Empty.elim
          (fun v => v.elim)).mp h1
      exact hU True ((hψ Unit (fun _ => True)).mpr h2)
    | all f => exact False.elim hex
    | ex f =>
      have h1 : ∃ y : Bool, f.holds (fun b : Bool => b = true) (fun _ => y) :=
        (hψ Bool (fun b => b = true)).mp hB
      obtain ⟨y, hy⟩ := h1
      have h2 : ∃ w : Unit, f.holds (fun _ : Unit => y = true) (fun _ => w) :=
        ⟨(), (inv Unit f Bool Unit (fun b => b = true) (fun _ => y = true) (fun _ => y)
          (fun _ => ()) (fun _ => Iff.rfl)).mp hy⟩
      exact hU (y = true) ((hψ Unit (fun _ => y = true)).mpr h2)
    | allEx f => exact False.elim hex
