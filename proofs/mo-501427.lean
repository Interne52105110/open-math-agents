import OMAStatements.S_mo_501427
import Mathlib

/-!
(1) is a finite check. (2) uses the multiplicities `-M i 0 * M 0 0` and `-M 0 j * M 0 0`,
since `M 0 0 ^ 2 = 1`. (3) projects onto the orthogonal complement of `span(α₀, β₀)` with
`ε = ω(α₀, β₀)`, `ε ^ 2 = 1`; the destabilized curves are `α_{i+1} - ε ω(α_{i+1}, β₀) α₀`
and `β_{i+1} + ε ω(β_{i+1}, α₀) β₀`. (4) follows a path in the region graph and detours
through the capping disk whenever it leaves the remaining subsurface.
-/

open OMA.S_mo_501427 in
theorem OMA.solution : type_of% @OMA.S_mo_501427.main := by
  refine ⟨⟨?_, by decide, ?_, ?_⟩, ?_, ?_, ?_⟩
  · have h : ∀ x y : Fin 4, ∃ k : Fin 4, iterPerm boundaryPerm k.val x = y := by decide
    intro x y
    obtain ⟨k, hk⟩ := h x y
    exact ⟨k.val, k.isLt, hk⟩
  · intro k h0 h4 x
    interval_cases k <;> (revert x; decide)
  · intro g hg
    simp only [closedSurfaceEuler]
    omega
  · intro g hg M hM
    have he : M ⟨0, hg⟩ ⟨0, hg⟩ * M ⟨0, hg⟩ ⟨0, hg⟩ = 1 := by
      rcases hM with h | h <;> simp [h]
    have r1 : ∀ (cs : Fin g → ℤ) (j' : Fin g), applyRowSlides M cs ⟨0, hg⟩ j' = M ⟨0, hg⟩ j' :=
      fun _ _ => if_pos rfl
    have r2 : ∀ (cs : Fin g → ℤ) (i j' : Fin g), i.val ≠ 0 →
        applyRowSlides M cs i j' = M i j' + cs i * M ⟨0, hg⟩ j' :=
      fun _ _ _ h => if_neg h
    have c1 : ∀ (N : Fin g → Fin g → ℤ) (ds : Fin g → ℤ) (i : Fin g),
        applyColSlides N ds i ⟨0, hg⟩ = N i ⟨0, hg⟩ :=
      fun _ _ _ => if_pos rfl
    have c2 : ∀ (N : Fin g → Fin g → ℤ) (ds : Fin g → ℤ) (i j' : Fin g), j'.val ≠ 0 →
        applyColSlides N ds i j' = N i j' + ds j' * N i ⟨0, hg⟩ :=
      fun _ _ _ _ h => if_neg h
    refine ⟨fun i => -(M i ⟨0, hg⟩ * M ⟨0, hg⟩ ⟨0, hg⟩),
      fun j => -(M ⟨0, hg⟩ j * M ⟨0, hg⟩ ⟨0, hg⟩), ?_⟩
    dsimp only
    refine ⟨?_, fun j hj => ?_, fun i hi => ?_⟩
    · rw [c1, r1]
    · rw [c2 _ _ _ _ hj, r1, r1]
      linear_combination (-(M ⟨0, hg⟩ j)) * he
    · rw [c1, r2 _ _ _ hi]
      linear_combination (-(M i ⟨0, hg⟩)) * he
  · intro d g hg L α β hε hαα hββ
    rcases g with _ | m
    · exact absurd hg (by omega)
    rw [Nat.add_sub_cancel]
    have hε2 : L.ω (α ⟨0, hg⟩) (β ⟨0, hg⟩) * L.ω (α ⟨0, hg⟩) (β ⟨0, hg⟩) = 1 := by
      rcases hε with h | h
      · linear_combination (L.ω (α ⟨0, hg⟩) (β ⟨0, hg⟩) + 1) * h
      · linear_combination (L.ω (α ⟨0, hg⟩) (β ⟨0, hg⟩) - 1) * h
    have hba : L.ω (β ⟨0, hg⟩) (α ⟨0, hg⟩) = -L.ω (α ⟨0, hg⟩) (β ⟨0, hg⟩) := L.ω_skew _ _
    have hR : ∀ u v w, L.ω u (zVecAdd v w) = L.ω u v + L.ω u w := by
      intro u v w
      rw [L.ω_skew u (zVecAdd v w), L.ω_add_left, L.ω_skew v u, L.ω_skew w u]
      ring
    have hRs : ∀ c u v, L.ω u (zVecSmul c v) = c * L.ω u v := by
      intro c u v
      rw [L.ω_skew u (zVecSmul c v), L.ω_smul_left, L.ω_skew v u]
      ring
    have hZS : ∀ (k : ℕ) (f : Fin k → Fin d → ℤ) (t : Fin d), zVecSum k f t = ∑ i, f i t := by
      intro k
      induction k with
      | zero => intro f t; rw [Finset.univ_eq_empty, Finset.sum_empty]; rfl
      | succ k ih => intro f t; rw [Fin.sum_univ_castSucc, ← ih]; rfl
    refine ⟨fun x => ?_, ?_⟩
    · refine ⟨L.ω (α ⟨0, hg⟩) (β ⟨0, hg⟩) * L.ω x (β ⟨0, hg⟩),
        -(L.ω (α ⟨0, hg⟩) (β ⟨0, hg⟩) * L.ω x (α ⟨0, hg⟩)),
        zVecAdd (zVecAdd x (zVecSmul (-(L.ω (α ⟨0, hg⟩) (β ⟨0, hg⟩) * L.ω x (β ⟨0, hg⟩)))
          (α ⟨0, hg⟩))) (zVecSmul (L.ω (α ⟨0, hg⟩) (β ⟨0, hg⟩) * L.ω x (α ⟨0, hg⟩))
          (β ⟨0, hg⟩)), ?_, ?_, ?_, ?_⟩
      · funext k
        simp only [zVecAdd, zVecSmul]
        ring
      · simp only [L.ω_add_left, L.ω_smul_left, hαα, hba]
        linear_combination (-(L.ω x (α ⟨0, hg⟩))) * hε2
      · simp only [L.ω_add_left, L.ω_smul_left, hββ]
        linear_combination (-(L.ω x (β ⟨0, hg⟩))) * hε2
      · intro a' b' y' hx' h1 h2
        have e1 : L.ω x (α ⟨0, hg⟩) = a' * L.ω (α ⟨0, hg⟩) (α ⟨0, hg⟩) +
            b' * L.ω (β ⟨0, hg⟩) (α ⟨0, hg⟩) + L.ω y' (α ⟨0, hg⟩) := by
          rw [hx', L.ω_add_left, L.ω_add_left, L.ω_smul_left, L.ω_smul_left]
        have e2 : L.ω x (β ⟨0, hg⟩) = a' * L.ω (α ⟨0, hg⟩) (β ⟨0, hg⟩) +
            b' * L.ω (β ⟨0, hg⟩) (β ⟨0, hg⟩) + L.ω y' (β ⟨0, hg⟩) := by
          rw [hx', L.ω_add_left, L.ω_add_left, L.ω_smul_left, L.ω_smul_left]
        have ha' : a' = L.ω (α ⟨0, hg⟩) (β ⟨0, hg⟩) * L.ω x (β ⟨0, hg⟩) := by
          linear_combination (-L.ω (α ⟨0, hg⟩) (β ⟨0, hg⟩)) * e2 + (-a') * hε2 +
            (-L.ω (α ⟨0, hg⟩) (β ⟨0, hg⟩) * b') * hββ ⟨0, hg⟩ ⟨0, hg⟩ +
            (-L.ω (α ⟨0, hg⟩) (β ⟨0, hg⟩)) * h2
        have hb' : b' = -(L.ω (α ⟨0, hg⟩) (β ⟨0, hg⟩) * L.ω x (α ⟨0, hg⟩)) := by
          linear_combination (L.ω (α ⟨0, hg⟩) (β ⟨0, hg⟩)) * e1 + (-b') * hε2 +
            (L.ω (α ⟨0, hg⟩) (β ⟨0, hg⟩) * a') * hαα ⟨0, hg⟩ ⟨0, hg⟩ +
            (L.ω (α ⟨0, hg⟩) (β ⟨0, hg⟩) * b') * hba +
            (L.ω (α ⟨0, hg⟩) (β ⟨0, hg⟩)) * h1
        refine ⟨ha', hb', ?_⟩
        funext k
        have h3 := congrFun hx' k
        simp only [zVecAdd, zVecSmul] at h3 ⊢
        linear_combination -h3 - (α ⟨0, hg⟩ k) * ha' - (β ⟨0, hg⟩ k) * hb'
    · refine ⟨fun i => zVecAdd (α i.succ)
          (zVecSmul (-(L.ω (α ⟨0, hg⟩) (β ⟨0, hg⟩) * L.ω (α i.succ) (β ⟨0, hg⟩))) (α ⟨0, hg⟩)),
        fun i => zVecAdd (β i.succ)
          (zVecSmul (L.ω (α ⟨0, hg⟩) (β ⟨0, hg⟩) * L.ω (β i.succ) (α ⟨0, hg⟩)) (β ⟨0, hg⟩)),
        fun i => ⟨?_, ?_, ?_, ?_⟩, fun i j => ⟨?_, ?_⟩, ?_, ?_⟩
      · simp only [L.ω_add_left, L.ω_smul_left, hαα, mul_zero, add_zero]
      · simp only [L.ω_add_left, L.ω_smul_left]
        linear_combination (-(L.ω (α i.succ) (β ⟨0, hg⟩))) * hε2
      · simp only [L.ω_add_left, L.ω_smul_left, hba]
        linear_combination (-(L.ω (β i.succ) (α ⟨0, hg⟩))) * hε2
      · simp only [L.ω_add_left, L.ω_smul_left, hββ, mul_zero, add_zero]
      · simp only [L.ω_add_left, L.ω_smul_left, hR, hRs, hαα, mul_zero, add_zero]
      · simp only [L.ω_add_left, L.ω_smul_left, hR, hRs, hββ, mul_zero, add_zero]
      · intro hind c' hc' i
        have hsum : ∀ t, ∑ i, c' i * (α i.succ t + -(L.ω (α ⟨0, hg⟩) (β ⟨0, hg⟩) *
            L.ω (α i.succ) (β ⟨0, hg⟩)) * α ⟨0, hg⟩ t) = 0 := by
          intro t
          have h := congrFun hc' t
          rw [hZS] at h
          simp only [zVecSmul, zVecAdd, zVecZero] at h
          exact h
        have hc := hind (Fin.cons (∑ i, c' i * -(L.ω (α ⟨0, hg⟩) (β ⟨0, hg⟩) *
            L.ω (α i.succ) (β ⟨0, hg⟩))) c') ?_ i.succ
        · rw [Fin.cons_succ] at hc
          exact hc
        · funext t
          rw [hZS, Fin.sum_univ_succ]
          simp only [zVecSmul, zVecZero, Fin.cons_zero, Fin.cons_succ]
          have e : ∑ i, c' i * (α i.succ t + -(L.ω (α ⟨0, hg⟩) (β ⟨0, hg⟩) *
              L.ω (α i.succ) (β ⟨0, hg⟩)) * α ⟨0, hg⟩ t) =
              (∑ i, c' i * -(L.ω (α ⟨0, hg⟩) (β ⟨0, hg⟩) * L.ω (α i.succ) (β ⟨0, hg⟩))) *
                α ⟨0, hg⟩ t + ∑ i, c' i * α i.succ t := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun i _ => by ring)
          have h := hsum t
          rw [e] at h
          exact h
      · intro hind c' hc' i
        have hsum : ∀ t, ∑ i, c' i * (β i.succ t + L.ω (α ⟨0, hg⟩) (β ⟨0, hg⟩) *
            L.ω (β i.succ) (α ⟨0, hg⟩) * β ⟨0, hg⟩ t) = 0 := by
          intro t
          have h := congrFun hc' t
          rw [hZS] at h
          simp only [zVecSmul, zVecAdd, zVecZero] at h
          exact h
        have hc := hind (Fin.cons (∑ i, c' i * (L.ω (α ⟨0, hg⟩) (β ⟨0, hg⟩) *
            L.ω (β i.succ) (α ⟨0, hg⟩))) c') ?_ i.succ
        · rw [Fin.cons_succ] at hc
          exact hc
        · funext t
          rw [hZS, Fin.sum_univ_succ]
          simp only [zVecSmul, zVecZero, Fin.cons_zero, Fin.cons_succ]
          have e : ∑ i, c' i * (β i.succ t + L.ω (α ⟨0, hg⟩) (β ⟨0, hg⟩) *
              L.ω (β i.succ) (α ⟨0, hg⟩) * β ⟨0, hg⟩ t) =
              (∑ i, c' i * (L.ω (α ⟨0, hg⟩) (β ⟨0, hg⟩) * L.ω (β i.succ) (α ⟨0, hg⟩))) *
                β ⟨0, hg⟩ t + ∑ i, c' i * β i.succ t := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun i _ => by ring)
          have h := hsum t
          rw [e] at h
          exact h
  · intro V G inRest onBdry hb hconn u v hu hv
    have key : ∀ x z, Reachable G.adj x z → inRest z = true →
        (inRest x = true → Reachable (cappedAdj G inRest onBdry) (some x) (some z)) ∧
        (inRest x = false → Reachable (cappedAdj G inRest onBdry) none (some z)) := by
      intro x z h
      induction h with
      | refl x =>
        intro hz
        exact ⟨fun _ => Reachable.refl _, fun h => absurd (hz.symm.trans h) (by decide)⟩
      | @step x y z hxy _ ih =>
        intro hz
        have ih' := ih hz
        refine ⟨fun hx => ?_, fun hx => ?_⟩
        · cases hy : inRest y
          · exact Reachable.step
              (show cappedAdj G inRest onBdry (some x) none from ⟨hx, hb x y hx hy hxy⟩)
              (ih'.2 hy)
          · exact Reachable.step
              (show cappedAdj G inRest onBdry (some x) (some y) from ⟨hx, hy, hxy⟩)
              (ih'.1 hy)
        · cases hy : inRest y
          · exact ih'.2 hy
          · exact Reachable.step
              (show cappedAdj G inRest onBdry none (some y) from
                ⟨hy, hb y x hy hx (G.symm x y hxy)⟩)
              (ih'.1 hy)
    exact (key u v (hconn u v) hv).1 hu
