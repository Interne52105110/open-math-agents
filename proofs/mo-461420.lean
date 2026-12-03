import OMAStatements.S_mo_461420
import Mathlib

/-!
The table takes the value 0 on the diagonal, 1 on edges inside a copy and 2 elsewhere, which gives
the metric axioms. If D dominates with at most k vertices, balls of radius < 1 are points, balls of
radius < 2 lie in one copy (at most card V points), and for radius ≥ 2 the copies of D cover
everything within distance 1. Conversely, covering the whole space (radius 2) with at most
(card V + 1) * k centres leaves some copy with at most k centres (pigeonhole), and their second
coordinates dominate G.
-/

open OMA.S_mo_461420 in
theorem OMA.solution : type_of% @OMA.S_mo_461420.main := by
  intro V _ _ _ G _
  dsimp only
  have h0 : ∀ x, metricTable G x x = 0 := fun x => by
    unfold metricTable
    exact if_pos rfl
  have hne : ∀ x y, x ≠ y → metricTable G x y = if x.1 = y.1 ∧ G.Adj x.2 y.2 then 1 else 2 :=
    fun x y h => by
      unfold metricTable
      exact if_neg h
  have hle : ∀ x y, metricTable G x y ≤ 2 := fun x y => by
    unfold metricTable
    split_ifs <;> omega
  have hge : ∀ x y, x ≠ y → 1 ≤ metricTable G x y := fun x y h => by
    rw [hne x y h]
    split_ifs <;> omega
  have hone : ∀ x y, metricTable G x y ≤ 1 ↔ x = y ∨ (x.1 = y.1 ∧ G.Adj x.2 y.2) := by
    intro x y
    by_cases h : x = y
    · subst h
      rw [h0]
      exact ⟨fun _ => Or.inl rfl, fun _ => by omega⟩
    · rw [hne x y h]
      split_ifs with h2
      · exact ⟨fun _ => Or.inr h2, fun _ => le_rfl⟩
      · exact ⟨fun h3 => absurd h3 (by omega), fun h3 => h3.elim (fun e => absurd e h)
          (fun e => absurd e h2)⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    by_cases h : x = y
    · subst h
      exact ⟨fun _ => rfl, fun _ => h0 _⟩
    · have := hge x y h
      exact ⟨fun h' => absurd h' (by omega), fun h' => absurd h' h⟩
  · intro x y
    by_cases h : x = y
    · subst h
      rfl
    · rw [hne x y h, hne y x (Ne.symm h)]
      exact if_congr ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩ rfl rfl
  · intro x y z
    by_cases hxy : x = y
    · subst hxy
      rw [h0]
      omega
    by_cases hyz : y = z
    · subst hyz
      rw [h0]
      omega
    have := hge x y hxy
    have := hge y z hyz
    have := hle x z
    omega
  · intro k
    unfold doublesAtMost dominates
    constructor
    · intro hd
      let c0 : Copies V := ((0 : Fin (Fintype.card V + 1)), Classical.arbitrary V)
      obtain ⟨C, hCcard, hC⟩ := hd c0 2 (by norm_num)
      have hCt : C.card ≤ (Finset.univ : Finset (Fin (Fintype.card V + 1))).card * k := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact hCcard
      obtain ⟨i, -, hi⟩ := Finset.exists_card_fiber_le_of_card_le_mul (f := Prod.fst)
        Finset.univ_nonempty hCt
      refine ⟨Finset.image Prod.snd {x ∈ C | x.1 = i}, Finset.card_image_le.trans hi, ?_⟩
      intro v
      obtain ⟨y, hyC, hy⟩ := hC (i, v) (by exact_mod_cast hle c0 (i, v))
      have hy' : metricTable G y (i, v) ≤ 1 := by
        have h22 : (2 : ℝ) / 2 = 1 := by norm_num
        rw [h22] at hy
        exact_mod_cast hy
      rcases (hone y (i, v)).1 hy' with e | ⟨e1, e2⟩
      · subst e
        exact ⟨v, Finset.mem_image.2 ⟨(i, v), Finset.mem_filter.2 ⟨hyC, rfl⟩, rfl⟩, Or.inl rfl⟩
      · exact ⟨y.2, Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨hyC, e1⟩, rfl⟩, Or.inr e2⟩
    · rintro ⟨D, hDcard, hD⟩ c r hr
      have hk : 1 ≤ k := by
        obtain ⟨y, hy, -⟩ := hD (Classical.arbitrary V)
        have := Finset.card_pos.2 ⟨y, hy⟩
        omega
      have hK1 : 0 < (Fintype.card V + 1) * k := Nat.mul_pos (Nat.succ_pos _) hk
      rcases lt_or_ge r 1 with h1 | h1
      · refine ⟨{c}, ?_, ?_⟩
        · rw [Finset.card_singleton]
          exact hK1
        · intro x hx
          refine ⟨c, Finset.mem_singleton_self c, ?_⟩
          have h2 : metricTable G c x < 1 := by exact_mod_cast hx.trans_lt h1
          rw [show metricTable G c x = 0 by omega, Nat.cast_zero]
          linarith
      rcases lt_or_ge r 2 with h2 | h2
      · refine ⟨Finset.univ.filter (fun x => metricTable G c x ≤ 1), ?_, ?_⟩
        · have hc : ((Finset.univ.filter (fun x => metricTable G c x ≤ 1) : Finset (Copies V)) :
              Set (Copies V)).InjOn Prod.snd := by
            intro x hx y hy hxy
            have fx : c.1 = x.1 := by
              rcases (hone c x).1 (Finset.mem_filter.1 hx).2 with e | e
              · rw [e]
              · exact e.1
            have fy : c.1 = y.1 := by
              rcases (hone c y).1 (Finset.mem_filter.1 hy).2 with e | e
              · rw [e]
              · exact e.1
            exact Prod.ext (fx.symm.trans fy) hxy
          have := Finset.card_le_card_of_injOn Prod.snd
            (fun x _ => Finset.mem_univ x.2) hc
          rw [Finset.card_univ] at this
          have h5 : Fintype.card V + 1 ≤ (Fintype.card V + 1) * k :=
            Nat.le_mul_of_pos_right _ hk
          omega
        · intro x hx
          have h3 : metricTable G c x < 2 := by exact_mod_cast hx.trans_lt h2
          refine ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩, ?_⟩
          rw [h0, Nat.cast_zero]
          linarith
      · refine ⟨(Finset.univ : Finset (Fin (Fintype.card V + 1))) ×ˢ D, ?_, ?_⟩
        · rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
          exact Nat.mul_le_mul_left _ hDcard
        · intro x _
          obtain ⟨y, hy, hy'⟩ := hD x.2
          refine ⟨(x.1, y), Finset.mem_product.2 ⟨Finset.mem_univ _, hy⟩, ?_⟩
          have h3 : metricTable G (x.1, y) x ≤ 1 := by
            rcases hy' with e | e
            · subst e
              exact (hone _ _).2 (Or.inl rfl)
            · exact (hone _ _).2 (Or.inr ⟨rfl, e⟩)
          have h4 : (metricTable G (x.1, y) x : ℝ) ≤ 1 := by exact_mod_cast h3
          linarith
