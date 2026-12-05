import OMAStatements.S_mo_140916
import Mathlib

/-!
Both distances are the maximum of the four linear forms (sign case analysis on the coordinates).
The bisector and cell statements then follow from elementary facts about the maximum of four
reals: it is attained, and it equals any value that dominates the four entries.
The rotation clause is the identity |a| + |b| = max |a + b| |a - b|.
-/

theorem OMA.solution : type_of% @OMA.S_mo_140916.main := by
  have M1 : ∀ (f : Fin 4 → ℝ) k, f k ≤ OMA.S_mo_140916.max4 f := by
    intro f k
    unfold OMA.S_mo_140916.max4
    fin_cases k
    · exact le_max_of_le_left (le_max_left _ _)
    · exact le_max_of_le_left (le_max_right _ _)
    · exact le_max_of_le_right (le_max_left _ _)
    · exact le_max_of_le_right (le_max_right _ _)
  have M2 : ∀ f : Fin 4 → ℝ, ∃ i, OMA.S_mo_140916.max4 f = f i := by
    intro f
    unfold OMA.S_mo_140916.max4
    rcases max_choice (max (f 0) (f 1)) (max (f 2) (f 3)) with h | h <;> rw [h]
    · rcases max_choice (f 0) (f 1) with h' | h'
      · exact ⟨0, h'⟩
      · exact ⟨1, h'⟩
    · rcases max_choice (f 2) (f 3) with h' | h'
      · exact ⟨2, h'⟩
      · exact ⟨3, h'⟩
  have M3 : ∀ (f : Fin 4 → ℝ) i, (∀ k, f k ≤ f i) → OMA.S_mo_140916.max4 f = f i := by
    intro f i h
    refine le_antisymm ?_ (M1 f i)
    unfold OMA.S_mo_140916.max4
    exact max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))
  have M4 : ∀ f : Fin 4 → ℝ, ∃ i, (∀ k, f k ≤ f i) ∧ OMA.S_mo_140916.max4 f = f i := by
    intro f
    obtain ⟨i, hi⟩ := M2 f
    exact ⟨i, fun k => hi ▸ M1 f k, hi⟩
  have habs1 : ∀ a b : ℝ, |a| + |b| = max (max (a + b) (a - b)) (max (-a + b) (-a - b)) := by
    intro a b
    apply le_antisymm
    · rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
      · exact le_max_of_le_left (le_max_of_le_left
          (by linarith [abs_of_nonneg ha, abs_of_nonneg hb]))
      · exact le_max_of_le_left (le_max_of_le_right
          (by linarith [abs_of_nonneg ha, abs_of_nonpos hb]))
      · exact le_max_of_le_right (le_max_of_le_left
          (by linarith [abs_of_nonpos ha, abs_of_nonneg hb]))
      · exact le_max_of_le_right (le_max_of_le_right
          (by linarith [abs_of_nonpos ha, abs_of_nonpos hb]))
    · exact max_le
        (max_le (by linarith [le_abs_self a, le_abs_self b, neg_abs_le a, neg_abs_le b])
          (by linarith [le_abs_self a, le_abs_self b, neg_abs_le a, neg_abs_le b]))
        (max_le (by linarith [le_abs_self a, le_abs_self b, neg_abs_le a, neg_abs_le b])
          (by linarith [le_abs_self a, le_abs_self b, neg_abs_le a, neg_abs_le b]))
  have habs2 : ∀ a b : ℝ, |a| + |b| = max |a + b| |a - b| := by
    intro a b
    apply le_antisymm
    · rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
      · exact le_max_of_le_left
          (by linarith [abs_of_nonneg ha, abs_of_nonneg hb, le_abs_self (a + b)])
      · exact le_max_of_le_right
          (by linarith [abs_of_nonneg ha, abs_of_nonpos hb, le_abs_self (a - b)])
      · exact le_max_of_le_right
          (by linarith [abs_of_nonpos ha, abs_of_nonneg hb, neg_abs_le (a - b)])
      · exact le_max_of_le_left
          (by linarith [abs_of_nonpos ha, abs_of_nonpos hb, neg_abs_le (a + b)])
    · exact max_le
        (abs_le.mpr ⟨by linarith [le_abs_self a, le_abs_self b, neg_abs_le a, neg_abs_le b],
          by linarith [le_abs_self a, le_abs_self b, neg_abs_le a, neg_abs_le b]⟩)
        (abs_le.mpr ⟨by linarith [le_abs_self a, le_abs_self b, neg_abs_le a, neg_abs_le b],
          by linarith [le_abs_self a, le_abs_self b, neg_abs_le a, neg_abs_le b]⟩)
  have hd : ∀ (one : Bool) (x p : OMA.S_mo_140916.Point),
      OMA.S_mo_140916.dist one x p = OMA.S_mo_140916.max4 (OMA.S_mo_140916.forms one x p) := by
    intro one x p
    cases one
    · show max |x.1 - p.1| |x.2 - p.2| =
        max (max (x.1 - p.1) (-(x.1 - p.1))) (max (x.2 - p.2) (-(x.2 - p.2)))
      rw [← abs_eq_max_neg, ← abs_eq_max_neg]
    · exact habs1 (x.1 - p.1) (x.2 - p.2)
  refine ⟨hd, ?_, ?_, ?_⟩
  · intro one p q x
    rw [hd, hd]
    constructor
    · intro h
      obtain ⟨i, hi, hi'⟩ := M4 (OMA.S_mo_140916.forms one x p)
      obtain ⟨j, hj, hj'⟩ := M4 (OMA.S_mo_140916.forms one x q)
      exact ⟨i, j, hi, hj, by rw [← hi', ← hj', h]⟩
    · rintro ⟨i, j, hi, hj, hij⟩
      rw [M3 _ i hi, M3 _ j hj, hij]
  · intro one S p q hp hq x
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : ∀ r ∈ S, OMA.S_mo_140916.dist one x p ≤ OMA.S_mo_140916.dist one x r := h1
      have h2' : ∀ r ∈ S, OMA.S_mo_140916.dist one x q ≤ OMA.S_mo_140916.dist one x r := h2
      obtain ⟨i, hi, hi'⟩ := M4 (OMA.S_mo_140916.forms one x p)
      obtain ⟨j, hj, hj'⟩ := M4 (OMA.S_mo_140916.forms one x q)
      have e : OMA.S_mo_140916.dist one x p = OMA.S_mo_140916.dist one x q :=
        le_antisymm (h1' q hq) (h2' p hp)
      refine ⟨i, j, hi, hj, ?_, fun r hr => ?_⟩
      · rw [← hi', ← hj', ← hd, ← hd]
        exact e
      · obtain ⟨k, hk⟩ := M2 (OMA.S_mo_140916.forms one x r)
        refine ⟨k, ?_⟩
        rw [← hi', ← hk, ← hd, ← hd]
        exact h1' r hr
    · rintro ⟨i, j, hi, hj, hij, hr⟩
      have ep : OMA.S_mo_140916.dist one x p = OMA.S_mo_140916.forms one x p i := by
        rw [hd, M3 _ i hi]
      have eq : OMA.S_mo_140916.dist one x q = OMA.S_mo_140916.forms one x p i := by
        rw [hd, M3 _ j hj, hij]
      have key : ∀ r ∈ S, OMA.S_mo_140916.forms one x p i ≤ OMA.S_mo_140916.dist one x r := by
        intro r hr'
        obtain ⟨k, hk⟩ := hr r hr'
        rw [hd]
        exact hk.trans (M1 _ k)
      refine Set.mem_inter ?_ ?_
      · show ∀ r ∈ S, OMA.S_mo_140916.dist one x p ≤ OMA.S_mo_140916.dist one x r
        exact fun r hr' => ep.trans_le (key r hr')
      · show ∀ r ∈ S, OMA.S_mo_140916.dist one x q ≤ OMA.S_mo_140916.dist one x r
        exact fun r hr' => eq.trans_le (key r hr')
  · intro x p
    show |x.1 - p.1| + |x.2 - p.2| = max |(x.1 + x.2) - (p.1 + p.2)| |(x.1 - x.2) - (p.1 - p.2)|
    have e1 : (x.1 + x.2) - (p.1 + p.2) = (x.1 - p.1) + (x.2 - p.2) := by ring
    have e2 : (x.1 - x.2) - (p.1 - p.2) = (x.1 - p.1) - (x.2 - p.2) := by ring
    rw [e1, e2]
    exact habs2 _ _
