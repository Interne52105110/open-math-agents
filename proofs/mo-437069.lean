import OMAStatements.S_mo_437069
import Mathlib

/-!
Moore bound: the sphere of radius `i+1` around `v` has at most `d (d-1)^i` vertices, since every
vertex at distance `i+1` has a neighbour at distance `i`, and a vertex at distance `i+1` has at most
`d-1` neighbours at distance `i+2` (one neighbour lies at distance `i`). Summing the spheres gives the
first bound. With `d = l+1`, `l ≥ 2`, the bound is at most `3 l^r ≤ 3 M`, which gives the second.
-/

theorem OMA.solution : type_of% @OMA.S_mo_437069.main := by
  intro V _ G _ hconn d hreg v r
  classical
  obtain ⟨S, hS⟩ : ∃ S : ℕ → Finset V, ∀ i w, w ∈ S i ↔ G.dist v w = i :=
    ⟨fun i => Finset.univ.filter (fun w => G.dist v w = i), by simp⟩
  have hpar : ∀ (i : ℕ) (w : V), G.dist v w = i + 1 → ∃ u, G.Adj w u ∧ G.dist v u = i := by
    intro i w hw
    obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist w v
    have hc := G.dist_comm (u := w) (v := v)
    rw [hc, hw] at hq
    cases q with
    | nil => simp at hq
    | cons h q' =>
      rename_i u
      refine ⟨u, h, ?_⟩
      have h1 := G.dist_le q'
      simp only [SimpleGraph.Walk.length_cons] at hq
      have h2 : G.dist v w ≤ G.dist v u + G.dist u w := hconn.dist_triangle
      have h3 : G.dist u w = 1 := G.dist_eq_one_iff_adj.mpr h.symm
      have h4 := G.dist_comm (u := u) (v := v)
      omega
  have hsucc : ∀ i, (S (i + 1)).card ≤ d * (d - 1) ^ i := by
    intro i
    induction i with
    | zero =>
      simp only [zero_add, pow_zero, mul_one]
      calc (S 1).card ≤ (G.neighborFinset v).card := by
            apply Finset.card_le_card
            intro w hw
            exact (G.mem_neighborFinset v w).2 (G.dist_eq_one_iff_adj.1 ((hS 1 w).1 hw))
        _ = d := by rw [G.card_neighborFinset_eq_degree, hreg v]
    | succ i ih =>
      have key : (S (i + 1 + 1)).card ≤ (S (i + 1)).card * (d - 1) := by
        have hsub : S (i + 1 + 1) ⊆ (S (i + 1)).biUnion
            (fun u => (G.neighborFinset u).filter (fun w => G.dist v w = i + 1 + 1)) := by
          intro w hw
          have hw' : G.dist v w = i + 1 + 1 := (hS _ _).1 hw
          obtain ⟨u, hu, hu'⟩ := hpar (i + 1) w hw'
          rw [Finset.mem_biUnion]
          exact ⟨u, (hS _ _).2 hu',
            Finset.mem_filter.2 ⟨(G.mem_neighborFinset u w).2 hu.symm, hw'⟩⟩
        refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
        rw [← smul_eq_mul]
        apply Finset.sum_le_card_nsmul
        intro u hu
        have hu' : G.dist v u = i + 1 := (hS _ _).1 hu
        obtain ⟨x, hx, hx'⟩ := hpar i u hu'
        calc ((G.neighborFinset u).filter (fun w => G.dist v w = i + 1 + 1)).card
            ≤ ((G.neighborFinset u).erase x).card := by
              apply Finset.card_le_card
              intro w hw
              rw [Finset.mem_filter] at hw
              rw [Finset.mem_erase]
              refine ⟨?_, hw.1⟩
              rintro rfl
              omega
          _ = d - 1 := by
              rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u x).2 hx),
                G.card_neighborFinset_eq_degree, hreg u]
      calc (S (i + 1 + 1)).card ≤ (S (i + 1)).card * (d - 1) := key
        _ ≤ d * (d - 1) ^ i * (d - 1) := Nat.mul_le_mul_right _ ih
        _ = d * (d - 1) ^ (i + 1) := by ring
  have h0 : (S 0).card ≤ 1 := by
    refine (Finset.card_le_card (t := {v}) ?_).trans (by simp)
    intro w hw
    rcases G.dist_eq_zero_iff_eq_or_not_reachable.1 ((hS 0 w).1 hw) with h | h
    · simp [h]
    · exact absurd (hconn.preconnected v w) h
  have hball : (OMA.S_mo_437069.reachedVertices G v r).card
      ≤ ∑ i ∈ Finset.range (r + 1), (S i).card := by
    refine (Finset.card_le_card ?_).trans (Finset.card_biUnion_le (s := Finset.range (r + 1)) (t := S))
    intro w hw
    rw [Finset.mem_biUnion]
    refine ⟨G.dist v w, ?_, (hS _ _).2 rfl⟩
    simp [OMA.S_mo_437069.reachedVertices] at hw
    rw [Finset.mem_range]
    omega
  have part1 : (OMA.S_mo_437069.reachedVertices G v r).card
      ≤ 1 + d * ∑ i ∈ Finset.range r, (d - 1) ^ i := by
    refine hball.trans ?_
    rw [Finset.sum_range_succ', Finset.mul_sum]
    have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.range r) => hsucc i)
    omega
  refine ⟨part1, ?_⟩
  intro l M p hl hd hM hcard
  subst hd
  have geo : ∀ n, (l + 1) * ∑ i ∈ Finset.range n, l ^ i + 1 ≤ 3 * l ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have h2 := Nat.mul_le_mul_left (l ^ n) hl
      nlinarith
  have hb : (OMA.S_mo_437069.reachedVertices G v r).card ≤ 3 * M := by
    have h1 := part1
    rw [Nat.add_sub_cancel] at h1
    have := geo r
    omega
  rcases Nat.eq_zero_or_pos p with hp | hp
  · subst hp
    simp [hcard]
  · have hlr : 0 < l ^ r := by positivity
    have hMR : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp
    have hb' : ((OMA.S_mo_437069.reachedVertices G v r).card : ℝ) ≤ 3 * M := by exact_mod_cast hb
    rw [hcard]
    push_cast
    rw [div_le_div_iff₀ (mul_pos (pow_pos hMR 2) hpR) (mul_pos hMR hpR)]
    refine (mul_le_mul_of_nonneg_right hb' (mul_pos hMR hpR).le).trans (le_of_eq (by ring))
