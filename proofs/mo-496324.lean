import OMAStatements.S_mo_496324
import Mathlib

/-!
Projection and normalization uniquely determine the transported operators.
The transported fixed point is small and hence unique.
-/

open OMA.S_mo_496324 in
theorem OMA.solution : type_of% @OMA.S_mo_496324.main := by
  intro T A B U V Y X p q inj hz ha hs hl hd hb ht small
  have H (x) : X.H (q x) = q (Y.H x) := by
    apply X.project
    · rw [← hl, Y.harm, hz]
    · exact ⟨q (Y.G x), by rw [← hl, Y.split, hs]⟩
  have G (x) : X.G (q x) = q (Y.G x) := by
    apply X.uniqueG
    · rw [X.split, H, ← hl, Y.split, hs]
    · exact X.normG _
    · rw [H, Y.normG, hz]
  have sol (t) : X.sol t = p (Y.sol t) := by
    apply X.unique t _ (small _ (Y.inBall t))
    exact (congrArg p (Y.fix t)).trans (by rw [ha, ht, hd, ← G, hb])
  have a : ∀ s t, quad X s t = q (quad Y s t) := by
    intro s t
    unfold quad
    rw [← ht, ← ht, ← hb, H]
  have b : ∀ t, kur X t = q (kur Y t) := by
    intro t
    unfold kur
    rw [sol, ← hb, H]
  have zero (x) : q x = X.zero ↔ x = Y.zero :=
    ⟨fun h => inj _ _ (h.trans hz.symm), fun h => (congrArg q h).trans hz⟩
  exact ⟨a, b, fun t => by rw [b, zero], fun t => by rw [a, zero]⟩
