import OMAStatements.S_mo_389546
import Mathlib

/-!
Colour vertices outside S by f on L and by g off L; edges outside S stay on one side of L,
so this is proper there. Each vertex of S has at most two neighbours, none in S, so it can be
given a third colour avoiding both. The result agrees with f on A and with g on B.
-/

theorem OMA.solution : type_of% @OMA.S_mo_389546.main := by
  classical
  intro V G A B L S hA hB hside hind hdeg f g
  let c₀ : V → Fin 3 := fun v => if v ∈ L then f v else g v
  have hfree : ∀ x y : Fin 3, ∃ c : Fin 3, c ≠ x ∧ c ≠ y := by decide
  have hpick : ∀ v, v ∈ S → ∃ c : Fin 3, ∀ w, G.Adj v w → c ≠ c₀ w := by
    intro v hv
    obtain ⟨a, b, hab⟩ := hdeg v hv
    obtain ⟨c, hca, hcb⟩ := hfree (c₀ a) (c₀ b)
    refine ⟨c, fun w hw => ?_⟩
    rcases hab w hw with rfl | rfl
    · exact hca
    · exact hcb
  choose! pick hpick using hpick
  let col : V → Fin 3 := fun v => if v ∈ S then pick v else c₀ v
  have hvalid : ∀ {v w : V}, G.Adj v w → col v ≠ col w := by
    intro v w hadj
    by_cases hv : v ∈ S
    · have hw : w ∉ S := hind hadj hv
      simp only [col, if_pos hv, if_neg hw]
      exact hpick v hv w hadj
    · by_cases hw : w ∈ S
      · simp only [col, if_neg hv, if_pos hw]
        exact Ne.symm (hpick w hw v hadj.symm)
      · simp only [col, if_neg hv, if_neg hw, c₀]
        by_cases hvL : v ∈ L
        · have hwL : w ∈ L := (hside hadj hv hw).1 hvL
          rw [if_pos hvL, if_pos hwL]
          exact f.valid hadj
        · have hwL : w ∉ L := fun h => hvL ((hside hadj hv hw).2 h)
          rw [if_neg hvL, if_neg hwL]
          exact g.valid hadj
  refine ⟨SimpleGraph.Coloring.mk col hvalid, ?_, ?_⟩
  · intro x hx
    obtain ⟨hxL, hxS⟩ := hA hx
    show col x = f x
    simp only [col, c₀, if_neg hxS, if_pos hxL]
  · intro x hx
    obtain ⟨hxL, hxS⟩ := hB hx
    show col x = g x
    simp only [col, c₀, if_neg hxS]
    exact if_neg hxL
