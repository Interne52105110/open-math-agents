import OMAStatements.S_mo_218258
import Mathlib

/-!
G is the cube graph (adjacent iff the indices differ in one bit), H is the Wagner graph
(adjacent iff the indices differ by 1 or 4 mod 8). Distances from 0 are computed by a
breadth-first labelling `d` that is checked by `decide`: `d 0 = 0`, every other vertex has
a neighbour with label one less, and labels of adjacent vertices differ by at most one.
Layer sizes then become finset cardinalities, also checked by `decide`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_218258.main := by
  have bfs : ∀ (K : SimpleGraph (Fin 8)) (d : Fin 8 → ℕ), d 0 = 0 → (∀ w, d w = 0 → w = 0) →
      (∀ w, d w ≠ 0 → ∃ m, K.Adj m w ∧ d m + 1 = d w) →
      (∀ u v, K.Adj u v → d v ≤ d u + 1) → ∀ w, K.edist 0 w = d w := by
    intro K d hd0 h0 hpar hlip
    have up : ∀ n w, d w = n → ∃ p : K.Walk 0 w, p.length = n := by
      intro n
      induction n with
      | zero => intro w hw; rw [h0 w hw]; exact ⟨SimpleGraph.Walk.nil, rfl⟩
      | succ n ih =>
        intro w hw
        obtain ⟨m, hm, hmd⟩ := hpar w (by omega)
        obtain ⟨p, hp⟩ := ih m (by omega)
        exact ⟨p.concat hm, by rw [SimpleGraph.Walk.length_concat, hp]⟩
    have low : ∀ u w (p : K.Walk u w), d w ≤ d u + p.length := by
      intro u w p
      induction p with
      | nil => simp
      | cons h p ih => rw [SimpleGraph.Walk.length_cons]; have := hlip _ _ h; omega
    intro w
    obtain ⟨p, hp⟩ := up (d w) w rfl
    have hle : K.edist 0 w ≤ d w := by rw [← hp]; exact SimpleGraph.edist_le p
    obtain ⟨q, hq⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle)
    have h2 := low 0 w q
    rw [← hq] at hle ⊢
    have h1 : q.length ≤ d w := by exact_mod_cast hle
    rw [hd0] at h2
    exact_mod_cast (show q.length = d w by omega)
  have layer : ∀ (K : SimpleGraph (Fin 8)) (d : Fin 8 → ℕ), (∀ w, K.edist 0 w = d w) →
      ∀ k, OMA.S_mo_218258.layerSize K 0 k = (Finset.univ.filter fun w => d w = k).card := by
    intro K d hd k
    unfold OMA.S_mo_218258.layerSize
    rw [← Set.ncard_coe_finset]
    congr 1
    ext w
    simp [hd]
  have bound : ∀ (d : Fin 8 → ℕ) (c : ℕ), (∀ w, d w ≤ 3) →
      (∀ j < 4, (Finset.univ.filter fun w => d w = j).card ≤ c) →
      ∀ k, (Finset.univ.filter fun w => d w = k).card ≤ c := by
    intro d c hb hj k
    rcases Nat.lt_or_ge k 4 with h | h
    · exact hj k h
    · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun w _ hw => by
        have := hb w; omega)]
      exact Nat.zero_le _
  have conn : ∀ (K : SimpleGraph (Fin 8)) (d : Fin 8 → ℕ), (∀ w, K.edist 0 w = d w) →
      K.Connected := by
    intro K d hd
    have r0 : ∀ w, K.Reachable 0 w := fun w =>
      SimpleGraph.edist_ne_top_iff_reachable.mp (by rw [hd w]; exact ENat.natCast_ne_top _)
    exact SimpleGraph.Connected.mk fun u v => (r0 u).symm.trans (r0 v)
  have deg : ∀ (r : Fin 8 → Fin 8 → Prop) [DecidableRel r] (v : Fin 8),
      ((SimpleGraph.fromRel r).neighborSet v).ncard
        = (Finset.univ.filter fun w => v ≠ w ∧ (r v w ∨ r w v)).card := by
    intro r _ v
    rw [← Set.ncard_coe_finset]
    congr 1
    ext w
    simp
  have hG := bfs (SimpleGraph.fromRel fun i j : Fin 8 =>
      i.val ^^^ j.val = 1 ∨ i.val ^^^ j.val = 2 ∨ i.val ^^^ j.val = 4)
    ![0, 1, 1, 2, 1, 2, 2, 3] (by decide +kernel) (by decide +kernel)
    (by simp only [SimpleGraph.fromRel_adj]; decide +kernel)
    (by simp only [SimpleGraph.fromRel_adj]; decide +kernel)
  have hH := bfs (SimpleGraph.fromRel fun i j : Fin 8 =>
      j.val = (i.val + 1) % 8 ∨ j.val = (i.val + 4) % 8)
    ![0, 1, 2, 2, 1, 2, 2, 1] (by decide +kernel) (by decide +kernel)
    (by simp only [SimpleGraph.fromRel_adj]; decide +kernel)
    (by simp only [SimpleGraph.fromRel_adj]; decide +kernel)
  refine ⟨_, _, conn _ _ hG, conn _ _ hH, fun v => ?_, fun v => ?_, ?_, ?_,
    fun k => ?_, fun k => ?_⟩
  · rw [deg]; revert v; decide +kernel
  · rw [deg]; revert v; decide +kernel
  · rw [layer _ _ hG]; decide +kernel
  · rw [layer _ _ hH]; decide +kernel
  · rw [layer _ _ hG]; exact bound _ _ (by decide +kernel) (by decide +kernel) k
  · rw [layer _ _ hH]; exact bound _ _ (by decide +kernel) (by decide +kernel) k
