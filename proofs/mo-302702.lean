import OMAStatements.S_mo_302702
import Mathlib

/-!
A path in the group gives a homotopy by evaluation. The real line maps
densely into the solenoid by successive halving. Uniqueness of path lifts
forces the coordinates of a reachable point to converge to zero.
-/

open OMA.S_mo_302702 in
theorem OMA.solution : type_of% @OMA.S_mo_302702.main := by
  classical
  constructor
  · intro G _ _ _
    constructor
    · constructor
      intro a ha g
      obtain ⟨p⟩ := (show Joined (1 : G) a from ha)
      exact ⟨⟨⟨fun t => g * p t * g⁻¹, by fun_prop⟩, by simp, by simp⟩⟩
    intro X _ _ _
    have act (g h : G) (hg : Joined g h) :
        ContinuousMap.Homotopic (leftActionMap (X := X) g) (leftActionMap (X := X) h) := by
      obtain ⟨p⟩ := hg
      exact ⟨{ toFun := fun z => p z.1 • z.2
               continuous_toFun := by fun_prop
               map_zero_left := by intro x; simp [leftActionMap]
               map_one_left := by intro x; simp [leftActionMap] }⟩
    refine ⟨act, ?_⟩
    intro M ρ hr
    constructor
    · intro g h hj
      refine hr _ _ (act g h ?_)
      obtain ⟨p⟩ := (show Joined (1 : G) (g⁻¹ * h) from hj)
      exact ⟨⟨⟨fun t => g * p t, by fun_prop⟩, by simp, by simp⟩⟩
    · intro hc g
      have e : leftActionMap (X := X) (1 : G) = ContinuousMap.id X := by
        ext x
        simp [leftActionMap]
      rw [← e]
      exact hr _ _ (act _ _ (PathConnectedSpace.joined _ _))
  have cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  have closed : IsClosed (dyadicSolenoid : Set (ℕ → (AddCircle (1 : ℝ)))) := by
    change IsClosed {x : ℕ → (AddCircle (1 : ℝ)) | ∀ n : ℕ, x (n+1) + x (n+1) = x n}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun n => isClosed_eq (by fun_prop) (by fun_prop)
  refine ⟨isCompact_iff_compactSpace.mp closed.isCompact, inferInstance, ?_, ?_⟩
  · let f : ℝ → dyadicSolenoid := fun t => ⟨fun n => ((t / 2^n : ℝ) : (AddCircle (1 : ℝ))), by
      intro n
      change ((t / 2^(n+1) : ℝ) : (AddCircle (1 : ℝ))) + ((t / 2^(n+1) : ℝ) : (AddCircle (1 : ℝ))) = ((t / 2^n : ℝ) : (AddCircle (1 : ℝ)))
      rw [← AddCircle.coe_add]
      congr 1
      rw [pow_succ]
      ring⟩
    have cf : Continuous f := by
      apply Continuous.subtype_mk
      exact continuous_pi fun n => cov.continuous.comp (continuous_id.div_const _)
    have df : DenseRange f := by
      intro x
      have rep (n : ℕ) : ∃ t, (f t).val n = x.val n := by
        obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (x.val n)
        refine ⟨y * 2^n, ?_⟩
        change ((y * 2^n / 2^n : ℝ) : (AddCircle (1 : ℝ))) = _
        rw [mul_div_cancel_right₀ _ (by positivity)]
        exact hy
      choose t ht using rep
      have agree (i n : ℕ) (hin : i ≤ n) : (f (t n)).val i = x.val i := by
        induction hin using Nat.decreasingInduction with
        | self => exact ht n
        | of_succ i _ ih => rw [← (f (t n)).property i, ← x.property i, ih]
      apply mem_closure_of_tendsto (f := fun n => f (t n)) (b := Filter.atTop)
      · rw [tendsto_subtype_rng, tendsto_pi_nhds]
        intro i
        exact tendsto_const_nhds.congr' ((Filter.eventually_ge_atTop i).mono fun n hn =>
          (agree i n hn).symm)
      · exact Filter.Eventually.of_forall fun n => ⟨_, rfl⟩
    have : PreconnectedSpace dyadicSolenoid := df.preconnectedSpace cf
    exact ⟨inferInstance⟩
  · let c : (AddCircle (1 : ℝ)) := ((1/3 : ℝ) : AddCircle (1 : ℝ))
    have hc : c ≠ 0 := by
      intro h
      obtain ⟨z,hz⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ) (x := 1/3)).mp h
      rw [zsmul_eq_mul, mul_one] at hz
      have lo : (0 : ℤ) < z := by exact_mod_cast (show (0 : ℝ) < z by linarith)
      have hi : z < (1 : ℤ) := by exact_mod_cast (show (z : ℝ) < 1 by linarith)
      omega
    have tri : c + c + c = 0 := by
      unfold c
      rw [← AddCircle.coe_add, ← AddCircle.coe_add, AddCircle.coe_eq_zero_iff]
      exact ⟨1, by norm_num⟩
    let u : ℕ → (AddCircle (1 : ℝ)) := fun n => Nat.rec c (fun _ z => -z) n
    have step (n : ℕ) : u (n+1) = -u n := rfl
    have vals (n : ℕ) : u n = c ∨ u n = -c := by
      induction n with
      | zero => exact Or.inl rfl
      | succ n ih => rw [step]; rcases ih with h|h <;> simp [h]
    let a : dyadicSolenoid := ⟨u, by
      intro n
      rw [step]
      rcases vals n with h|h
      · rw [h, ← neg_add, eq_neg_of_add_eq_zero_left tri, neg_neg]
      · rw [h, neg_neg, eq_neg_of_add_eq_zero_left tri]⟩
    have bad : ¬ Joined (0 : dyadicSolenoid) a := by
      rintro ⟨p⟩
      let g (n : ℕ) : C(unitInterval, (AddCircle (1 : ℝ))) :=
        ⟨fun t => (p t).val n, (continuous_apply n).comp (continuous_subtype_val.comp p.continuous)⟩
      have gz (n : ℕ) : g n 0 = ((0 : ℝ) : (AddCircle (1 : ℝ))) := by
        change (p 0).val n = _
        rw [p.source, AddCircle.coe_zero]
        rfl
      let L (n : ℕ) := cov.liftPath (g n) 0 (gz n)
      have lift (n : ℕ) (t : unitInterval) : (L n t : (AddCircle (1 : ℝ))) = (p t).val n :=
        congrFun (cov.liftPath_lifts (g n) 0 (gz n)) t
      have pair (n : ℕ) : (fun t => L (n+1) t + L (n+1) t) = ⇑(L n) := by
        refine cov.eq_of_comp_eq ((L (n+1)).continuous.add (L (n+1)).continuous) (L n).continuous ?_ 0 ?_
        · funext t
          simp only [Function.comp_apply, AddCircle.coe_add, lift]
          exact (p t).property n
        · simp [L, cov.liftPath_zero]
      have form (n : ℕ) : L n 1 = L 0 1 * (1/2 : ℝ)^n := by
        induction n with
        | zero => simp
        | succ n ih =>
          have he : L (n+1) 1 + L (n+1) 1 = L n 1 := congrFun (pair n) 1
          rw [pow_succ]
          linarith
      have lim : Filter.Tendsto (fun n => L n 1) Filter.atTop (nhds 0) := by
        have hlim : Filter.Tendsto (fun n : ℕ => L 0 1 * (1/2 : ℝ)^n) Filter.atTop (nhds 0) := by
          simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
            (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1)).const_mul (L 0 1)
        exact hlim.congr' (Filter.Eventually.of_forall fun n => (form n).symm)
      have lim' := (cov.continuous.tendsto 0).comp lim
      have mem : ((0 : ℝ) : (AddCircle (1 : ℝ))) ∈ ({c, -c} : Set (AddCircle (1 : ℝ))) := by
        apply ((Set.finite_singleton (-c)).insert c).isClosed.mem_of_tendsto lim'
        apply Filter.Eventually.of_forall
        intro n
        change (L n 1 : (AddCircle (1 : ℝ))) ∈ _
        rw [lift, p.target]
        exact vals n
      rcases (show (0 : AddCircle (1 : ℝ)) = c ∨ 0 = -c by simpa only [AddCircle.coe_zero, Set.mem_insert_iff, Set.mem_singleton_iff] using mem) with h|h
      · exact hc h.symm
      · exact (neg_ne_zero.mpr hc) h.symm
    refine ⟨fun _ => bad (PathConnectedSpace.joined _ _), a, bad, ?_, ?_⟩
    · rintro ⟨H⟩
      apply bad
      apply Joined.symm
      exact ⟨⟨⟨fun t => H (t, 0), by fun_prop⟩, by simp, by simp⟩⟩
    · refine ⟨fun x => if Joined (0 : dyadicSolenoid) x then 1 else 0, ?_, ?_⟩
      · intro x y h
        simp only [show Joined (0 : dyadicSolenoid) x ↔ Joined 0 y from
          ⟨fun p => p.trans h, fun p => p.trans h.symm⟩]
      · simp [bad, Joined.refl]
