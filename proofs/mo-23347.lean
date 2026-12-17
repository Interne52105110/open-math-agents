import OMAStatements.S_mo_23347
import Mathlib

/-!
Differences of inputs admitting a common step form a subgroup.
Add the second input as a common auxiliary family to realize a relation.
-/

open OMA.S_mo_23347 FreeAbelianGroup in
theorem OMA.solution : type_of% @OMA.S_mo_23347.main := by
  intro X T x y hx hy
  have source {a b : FreeAbelianGroup X} (h : Step T a b) : Family a := by
    induction h with
    | keep h => exact h
    | split _ => exact .single _
    | sum _ _ i j => exact .sum i j
  have copies {a : FreeAbelianGroup X} (h : Family a) (n : ℕ) : Family (n • a) := by
    induction n with
    | zero => rw [zero_smul]; exact .empty
    | succ n ih => rw [succ_nsmul]; exact .sum ih h
  constructor
  · rintro ⟨n, hn, e⟩
    rw [← map_nsmul, smul_sub] at e
    have hm := (QuotientAddGroup.eq_zero_iff _).mp e
    have common (v : FreeAbelianGroup X) (hv : v ∈ relations T) :
        ∃ a b z, Step T a z ∧ Step T b z ∧ v = a - b := by
      unfold relations at hv
      induction hv using AddSubgroup.closure_induction with
      | mem v h =>
        obtain ⟨a,b,c,ht,rfl⟩ := h
        exact ⟨_, _, _, .split ht, .keep (.sum (.single a) (.single c)), rfl⟩
      | zero => exact ⟨0, 0, 0, .keep .empty, .keep .empty, (sub_self _).symm⟩
      | add v w _ _ i j =>
        obtain ⟨a,b,z,ha,hb,rfl⟩ := i
        obtain ⟨c,d,t,hc,hd,rfl⟩ := j
        exact ⟨_, _, _, .sum ha hc, .sum hb hd, by abel⟩
      | neg v _ i =>
        obtain ⟨a,b,z,ha,hb,rfl⟩ := i
        exact ⟨_, _, _, hb, ha, neg_sub _ _⟩
    obtain ⟨a,b,z,ha,hb,eq⟩ := common _ hm
    refine ⟨n, hn, b, n • y + z, source hb, ?_, .sum (.keep (copies hy n)) hb⟩
    rw [show n • x + b = n • y + a by
      calc
        _ = n • y + (n • x - n • y) + b := by abel
        _ = _ := by rw [eq]; abel]
    exact .sum (.keep (copies hy n)) ha
  · rintro ⟨n, hn, u, z, _, h, g⟩
    have rel {a b : FreeAbelianGroup X} (s : Step T a b) : a - b ∈ relations T := by
      induction s with
      | keep _ => rw [sub_self]; exact zero_mem _
      | @split a b c ht => exact AddSubgroup.subset_closure ⟨a,b,c,ht,rfl⟩
      | sum _ _ i j => rw [add_sub_add_comm]; exact add_mem i j
    refine ⟨n, hn, ?_⟩
    rw [← map_nsmul, smul_sub]
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    convert sub_mem (rel h) (rel g) using 1
    abel
