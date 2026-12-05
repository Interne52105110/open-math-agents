import OMAStatements.S_mo_215363
import Mathlib

/-!
Every point is the limit of a sequence in the dense set `D` (first countable space), and limits are
unique (Hausdorff), so choosing such a sequence for every point gives an injection `V → (ℕ → D)`.
Hence `#V ≤ #D ^ ℵ₀ ≤ κ ^ ℵ₀`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_215363.main := by
  intro V _ _ _ _ _ _ _ κ ⟨D, hD, hκ⟩
  choose x hxD hxlim using fun v : V => mem_closure_iff_seq_limit.mp (hD v)
  let F : V → (ℕ → D) := fun v n => ⟨x v n, hxD v n⟩
  have hF : Function.Injective F := by
    intro v w h
    have h1 : x v = x w := funext fun n => congrArg Subtype.val (congrFun h n)
    exact tendsto_nhds_unique (hxlim v) (h1 ▸ hxlim w)
  calc Cardinal.mk V ≤ Cardinal.mk (ℕ → D) := Cardinal.mk_le_of_injective hF
    _ = Cardinal.mk D ^ Cardinal.aleph0 := by
      rw [Cardinal.mk_arrow]
      simp
    _ ≤ κ ^ Cardinal.aleph0 := Cardinal.power_le_power_right hκ
