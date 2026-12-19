import OMAStatements.S_mo_407141
import Mathlib

/-!
Compactness gives one neighborhood on which all differences lift into
the small ball. Injectivity on the doubled ball keeps every natural
multiple of each lift in the small ball, forcing the lift to vanish.
-/

theorem OMA.solution : type_of% @OMA.S_mo_407141.main := by
  intro V X Y S _ _ _ _ _ _ _ _ _ q r hr hq hi f hf
  suffices hl : IsLocallyConstant f from
    ⟨hl, fun _ => hl.apply_eq_of_preconnectedSpace⟩
  apply (IsLocallyConstant.iff_exists_open f).mpr
  intro s
  let U := q '' Metric.ball 0 r
  have hu : IsOpen U := hq _ Metric.isOpen_ball
  have hz : (0 : Y) ∈ U := ⟨0, Metric.mem_ball_self hr, map_zero q⟩
  let d : S × X → Y := fun p => f p.1 p.2 - f s p.2
  have hd : Continuous d := hf.sub (hf.comp (continuous_const.prodMk continuous_snd))
  obtain ⟨A, B, hA, _, hs, hB, hab⟩ := generalized_tube_lemma
    (isCompact_singleton (x := s)) (isCompact_univ (X := X)) (hu.preimage hd) (by
      rintro ⟨t, x⟩ ⟨ht, _⟩
      change t = s at ht
      subst t
      change f s x - f s x ∈ U
      rwa [sub_self])
  refine ⟨A, hA, hs rfl, ?_⟩
  intro t ht
  let g := f t - f s
  have hg (x : X) : g x ∈ U := hab (show (t, x) ∈ A ×ˢ B from ⟨ht, hB trivial⟩)
  apply sub_eq_zero.mp
  ext x
  change g x = 0
  obtain ⟨v, hv, he⟩ := hg x
  rw [Metric.mem_ball, dist_zero_right] at hv
  have hb (n : ℕ) : ‖n • v‖ < r := by
    induction n with
    | zero => simpa using hr
    | succ n ih =>
      obtain ⟨w, hw, hwg⟩ := hg ((n + 1) • x)
      rw [Metric.mem_ball, dist_zero_right] at hw
      have eq : (n + 1) • v = w := by
        apply hi
        · rw [Metric.mem_ball, dist_zero_right, succ_nsmul]
          linarith [norm_add_le (n • v) v]
        · rw [Metric.mem_ball, dist_zero_right]
          linarith
        · rw [map_nsmul, he, hwg, map_nsmul]
      rwa [eq]
  have hv0 : v = 0 := by
    by_contra hn
    obtain ⟨n, hn'⟩ := exists_nat_gt (r / ‖v‖)
    have := (div_lt_iff₀ (norm_pos_iff.mpr hn)).mp hn'
    have h := hb n
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast] at h
    exact this.not_ge h.le
  rw [← he, hv0, map_zero]
