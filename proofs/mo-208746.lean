import OMAStatements.S_mo_208746
import Mathlib

/-!
(→) A representation on `Fin 0 → ℂ` moves no vector, so a nontrivial representation of `E` of
dimension `k < d` forces `1 ≤ k < d`.
(←) Take `E = G × Perm (Fin 3)`, `π` the first projection and `ρ (g, s) = sign s • id` on
`Fin 1 → ℂ`. The element `(1, swap 0 1)` lies in the kernel, acts by `-1`, and does not commute
with `(1, swap 1 2)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_208746.main := by
  intro G _ _ d _hd
  constructor
  · rintro ⟨E, _, _, π, -, -, k, hk, ρ, g, v, hv⟩
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact absurd (Subsingleton.elim _ _) hv
    · omega
  · intro hd1
    refine ⟨G × Equiv.Perm (Fin 3), inferInstance, inferInstance, MonoidHom.fst _ _,
      fun g => ⟨(g, 1), rfl⟩, ?_, 1, hd1, ?_⟩
    · intro h
      have hm := h (show ((1 : G), Equiv.swap (0 : Fin 3) 1) ∈
        (MonoidHom.fst G (Equiv.Perm (Fin 3))).ker from MonoidHom.mem_ker.mpr rfl)
      rw [Subgroup.mem_center_iff] at hm
      exact absurd (congrArg Prod.snd (hm ((1 : G), Equiv.swap (1 : Fin 3) 2)))
        (by decide : ¬ (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 = Equiv.swap 0 1 * Equiv.swap 1 2))
    · refine ⟨(algebraMap ℂ (Module.End ℂ (Fin 1 → ℂ))).toMonoidHom.comp
        ((Units.coeHom ℂ).comp ((Units.map (Int.castRingHom ℂ).toMonoidHom).comp
          (Equiv.Perm.sign.comp (MonoidHom.snd G (Equiv.Perm (Fin 3)))))),
        ((1 : G), Equiv.swap (0 : Fin 3) 1), fun _ => 1, ?_⟩
      intro h
      have h0 := congrFun h 0
      norm_num at h0
