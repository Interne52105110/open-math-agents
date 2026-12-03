import OMAStatements.S_arxiv_2110_04225
import Mathlib

/-!
Both directions are linear integer arithmetic with parities, done by `omega` once the
relevant instances of the universally quantified hypotheses are instantiated. Parity of the
colors c i propagates along the chain by induction; the bound b ≤ 2 c j ≤ 2(r-2) - b for
every j ≤ g comes from the first component of the color bounds (or of Admissible b (c j) (c j)).
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_04225.main := by
  intro r hr g hg a b c ha hb hc
  simp only [OMA.S_arxiv_2110_04225.Admissible, OMA.S_arxiv_2110_04225.ColorBounds,
    OMA.S_arxiv_2110_04225.IsColor] at ha hb hc ⊢
  constructor
  · rintro ⟨hab, hag0, hbgg, hbg0, hai, hbii, hbi⟩
    have hpar : ∀ i, i ≤ g → c i % 2 = c 0 % 2 := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ j ih =>
        intro hj
        have h1 := ih (by omega)
        have h2 := hai j (by omega)
        omega
    have hb2 : ∀ j ≤ g, b ≤ 2 * c j ∧ 2 * c j ≤ 2 * (r - 2) - b := by
      intro j hj
      rcases Nat.lt_or_ge j g with h | h
      · have := hbii j h
        omega
      · have : j = g := by omega
        subst this
        omega
    refine ⟨by omega, by omega, ?_, by omega, fun i hi => ?_, ?_⟩
    · rcases Int.emod_two_eq_zero_or_one (c 0) with h0 | h0
      · left
        intro i hi
        have := hpar i hi
        omega
      · right
        intro i hi
        have := hpar i hi
        omega
    · have h1 := hb2 (i + 1) (by omega)
      have h2 := hai i hi
      have h3 := hbi i hi
      omega
    · have h1 := hb2 0 (by omega)
      omega
  · rintro ⟨ha2, hb2', hpar, hab, hcb, hcg⟩
    have hb2 : ∀ j ≤ g, b ≤ 2 * c j ∧ 2 * c j ≤ 2 * (r - 2) - b := by
      intro j hj
      cases j with
      | zero => exact hcg.1
      | succ k => exact (hcb k (by omega)).1
    have hp : ∀ i ≤ g, ∀ j ≤ g, c i % 2 = c j % 2 := by
      intro i hi j hj
      rcases hpar with h | h
      · rw [h i hi, h j hj]
      · rw [h i hi, h j hj]
    clear hpar
    refine ⟨?_, ?_, ?_, ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · omega
    · have h1 := hp g le_rfl 0 (by omega)
      have h2 := hb2 g le_rfl
      have h3 := hb2 0 (by omega)
      omega
    · have h2 := hb2 g le_rfl
      omega
    · have h1 := hp g le_rfl 0 (by omega)
      have h2 := hb2 g le_rfl
      have h3 := hb2 0 (by omega)
      omega
    · have h1 := hp i (by omega) (i + 1) (by omega)
      have h2 := hcb i hi
      omega
    · have h2 := hb2 i (by omega)
      omega
    · have h1 := hp i (by omega) (i + 1) (by omega)
      have h2 := hcb i hi
      have h3 := hb2 i (by omega)
      have h4 := hb2 (i + 1) (by omega)
      omega
