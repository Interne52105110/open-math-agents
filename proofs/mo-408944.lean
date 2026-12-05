import OMAStatements.S_mo_408944
import Mathlib

/-!
Take S to be a single vertex w of H with the largest out-count (any vertex if H is empty).
Since in-counts equal out-counts, N is twice the sum of the out-counts over H, hence at most
2 * #H * out(w). Every arrow leaving w ends at a different vertex (G has no loops), so the
arrows leaving S = {w} are exactly the out-arrows of w.
-/

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_408944.main := by
  intro V E _ _ _ G _ src dst hconn hadj _ hio H N
  rcases H.eq_empty_or_nonempty with h0 | hne
  · obtain ⟨v0⟩ := hconn.nonempty
    refine ⟨{v0}, SimpleGraph.Connected.of_subsingleton, ?_⟩
    show ∑ v ∈ H, (#{e : E | src e = v} + #{e : E | dst e = v}) ≤ _
    rw [h0, Finset.sum_empty]
    exact Nat.zero_le _
  · obtain ⟨w, -, hmax⟩ := Finset.exists_max_image H (fun v => #{e : E | src e = v}) hne
    refine ⟨{w}, SimpleGraph.Connected.of_subsingleton, ?_⟩
    have hiff : ∀ e : E, (src e ∈ ({w} : Set V) ∧ dst e ∉ ({w} : Set V)) ↔ src e = w := by
      intro e
      rw [Set.mem_singleton_iff, Set.mem_singleton_iff]
      constructor
      · exact fun h => h.1
      · intro h
        refine ⟨h, fun h' => (hadj e).ne (h.trans h'.symm)⟩
    have hcard : Nat.card {e : E // src e ∈ ({w} : Set V) ∧ dst e ∉ ({w} : Set V)}
        = #{e : E | src e = w} := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_eq_fintype_card,
        Fintype.card_subtype]
    rw [hcard]
    show ∑ v ∈ H, (#{e : E | src e = v} + #{e : E | dst e = v}) ≤ _
    calc ∑ v ∈ H, (#{e : E | src e = v} + #{e : E | dst e = v})
        = ∑ v ∈ H, 2 * #{e : E | src e = v} :=
          Finset.sum_congr rfl (fun v _ => by rw [← hio v]; ring)
      _ ≤ ∑ _v ∈ H, 2 * #{e : E | src e = w} :=
          Finset.sum_le_sum (fun v hv => Nat.mul_le_mul_left 2 (hmax v hv))
      _ = 2 * #H * #{e : E | src e = w} := by
          rw [Finset.sum_const, smul_eq_mul]
          ring
