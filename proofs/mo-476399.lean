import OMAStatements.S_mo_476399
import Mathlib

/-!
Part 1: the pairing gives Poincaré duality directly; the equivalences `e p` turn each square
`δ p` into `del (m + 1 - (p + 1))`, so injectivity, exactness and the cokernel transfer
(indices are matched after a `subst`). Parts 2 and 3 are finite computations.
-/

open OMA.S_mo_476399 in
theorem OMA.solution : type_of% @OMA.S_mo_476399.main := by
  have hmem : ∀ (R : Submodule ℚ (Fin 2 → Fin 2 → ℚ)) (z : Fin 2 → Fin 2 → ℚ),
      z ∈ quadDual R ↔ ∀ r ∈ R, quadPair r z = 0 := fun _ _ => Iff.rfl
  have ddle : ∀ R : Submodule ℚ (Fin 2 → Fin 2 → ℚ), R ≤ quadDual (quadDual R) := by
    intro R z hz
    rw [hmem]
    intro w hw
    rw [hmem] at hw
    rw [show quadPair w z = quadPair z w by unfold quadPair; ring]
    exact hw z hz
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro K _ m A _ _ pair C _ _ δ Kcx _ _ del e hpair hcomm
    refine ⟨fun p hp => ⟨LinearEquiv.ofBijective (pair p hp) (hpair p hp)⟩, ?_⟩
    have sq : ∀ p (hp : p < m + 1) (x : C p), (e (p + 1) hp) (δ p x) =
        del (m + 1 - (p + 1)) (((e p (by omega)).trans
          (idxCastEquiv K Kcx (by omega : m + 1 - p = m + 1 - (p + 1) + 1))) x) :=
      fun p hp x => LinearMap.congr_fun (hcomm p hp) x
    have lemI : ∀ (n : ℕ) (E1 : C 0 ≃ₗ[K] Kcx (n + 1)) (E2 : C (0 + 1) ≃ₗ[K] Kcx n),
        (∀ x, E2 (δ 0 x) = del n (E1 x)) →
        (Function.Injective (δ 0) ↔ Function.Injective (del n)) := by
      intro n E1 E2 h
      constructor
      · intro hi a b hab
        have h2 : δ 0 (E1.symm a) = δ 0 (E1.symm b) :=
          E2.injective (by rw [h, h, LinearEquiv.apply_symm_apply,
            LinearEquiv.apply_symm_apply, hab])
        exact E1.symm.injective (hi h2)
      · intro hi a b hab
        apply E1.injective
        apply hi
        rw [← h, ← h, hab]
    have lemX : ∀ (p n k : ℕ) (hk : n = k + 1) (E1 : C p ≃ₗ[K] Kcx (n + 1))
        (E2 : C (p + 1) ≃ₗ[K] Kcx n) (E3 : C (p + 1 + 1) ≃ₗ[K] Kcx k),
        (∀ x, E2 (δ p x) = del n (E1 x)) →
        (∀ x, E3 (δ (p + 1) x) = del k ((E2.trans (idxCastEquiv K Kcx hk)) x)) →
        (ExactAt (δ p) (δ (p + 1)) ↔ ExactAt (del (k + 1)) (del k)) := by
      intro p n k hk E1 E2 E3 h1 h2
      subst hk
      have h2' : ∀ x, E3 (δ (p + 1) x) = del k (E2 x) := h2
      have hR : LinearMap.range (del (k + 1)) =
          (LinearMap.range (δ p)).map (E2 : C (p + 1) →ₗ[K] Kcx (k + 1)) := by
        ext y
        constructor
        · rintro ⟨x', rfl⟩
          refine ⟨δ p (E1.symm x'), ⟨E1.symm x', rfl⟩, ?_⟩
          show E2 (δ p (E1.symm x')) = del (k + 1) x'
          rw [h1, LinearEquiv.apply_symm_apply]
        · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
          exact ⟨E1 x, (h1 x).symm⟩
      have hK : LinearMap.ker (del k) =
          (LinearMap.ker (δ (p + 1))).map (E2 : C (p + 1) →ₗ[K] Kcx (k + 1)) := by
        ext y
        constructor
        · intro hy
          rw [LinearMap.mem_ker] at hy
          refine ⟨E2.symm y, ?_, ?_⟩
          · show δ (p + 1) (E2.symm y) = 0
            apply E3.injective
            rw [h2', LinearEquiv.apply_symm_apply, hy, map_zero]
          · show E2 (E2.symm y) = y
            exact E2.apply_symm_apply y
        · rintro ⟨x, hx, rfl⟩
          have hx' : δ (p + 1) x = 0 := hx
          show del k (E2 x) = 0
          rw [← h2', hx', map_zero]
      unfold ExactAt
      rw [hR, hK]
      exact (Submodule.map_injective_of_injective
        (f := (E2 : C (p + 1) →ₗ[K] Kcx (k + 1))) E2.injective).eq_iff.symm
    have lemQ : ∀ (n : ℕ) (E1 : C m ≃ₗ[K] Kcx (n + 1)) (E2 : C (m + 1) ≃ₗ[K] Kcx n),
        (∀ x, E2 (δ m x) = del n (E1 x)) →
        Nonempty ((C (m + 1) ⧸ LinearMap.range (δ m)) ≃ₗ[K]
          (Kcx n ⧸ LinearMap.range (del n))) := by
      intro n E1 E2 h
      refine ⟨Submodule.Quotient.equiv _ _ E2 ?_⟩
      ext y
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨E1 x, (h x).symm⟩
      · rintro ⟨x', rfl⟩
        refine ⟨δ m (E1.symm x'), ⟨E1.symm x', rfl⟩, ?_⟩
        show E2 (δ m (E1.symm x')) = del n x'
        rw [h, LinearEquiv.apply_symm_apply]
    have hinj : Function.Injective (δ 0) ↔ Function.Injective (del m) := by
      have h := lemI (m + 1 - (0 + 1))
        ((e 0 (by omega)).trans (idxCastEquiv K Kcx (by omega)))
        (e (0 + 1) (by omega)) (sq 0 (by omega))
      have hn : m + 1 - (0 + 1) = m := by omega
      rw [hn] at h
      exact h
    have hex : (∀ q, q + 1 < m + 1 → ExactAt (del (q + 1)) (del q)) ↔
        (∀ p, p + 1 < m + 1 → ExactAt (δ p) (δ (p + 1))) := by
      have key : ∀ p, p + 1 < m + 1 → (ExactAt (δ p) (δ (p + 1)) ↔
          ExactAt (del (m + 1 - (p + 1 + 1) + 1)) (del (m + 1 - (p + 1 + 1)))) :=
        fun p hp => lemX p (m + 1 - (p + 1)) (m + 1 - (p + 1 + 1)) (by omega)
          ((e p (by omega)).trans (idxCastEquiv K Kcx (by omega)))
          (e (p + 1) (by omega)) (e (p + 1 + 1) (by omega))
          (sq p (by omega)) (sq (p + 1) (by omega))
      constructor
      · intro hq p hp
        exact (key p hp).2 (hq _ (by omega))
      · intro hp q hq
        obtain ⟨p, hp1, rfl⟩ : ∃ p, p + 1 < m + 1 ∧ q = m + 1 - (p + 1 + 1) :=
          ⟨m - 1 - q, by omega, by omega⟩
        exact (key p hp1).1 (hp p hp1)
    have hq : Nonempty ((Kcx 0 ⧸ LinearMap.range (del 0)) ≃ₗ[K] K) ↔
        Nonempty ((C (m + 1) ⧸ LinearMap.range (δ m)) ≃ₗ[K] K) := by
      obtain ⟨E⟩ := lemQ (m + 1 - (m + 1))
        ((e m (by omega)).trans (idxCastEquiv K Kcx (by omega)))
        (e (m + 1) (by omega)) (sq m (by omega))
      have hn : m + 1 - (m + 1) = 0 := by omega
      rw [hn] at E
      exact ⟨fun ⟨F⟩ => ⟨E.trans F⟩, fun ⟨F⟩ => ⟨E.symm.trans F⟩⟩
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨hinj.2 h1, hex.1 h2, hq.1 h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨hinj.1 h1, hex.2 h2, hq.2 h3⟩
  · intro a b c
    funext i
    fin_cases i <;> simp [mulQExt] <;> ring
  · intro a
    constructor <;> funext i <;> fin_cases i <;> simp [mulQExt]
  · intro v
    constructor
    · rintro ⟨h1, h2⟩
      have a1 := congrFun h1 1
      have a3 := congrFun h1 3
      have b3 := congrFun h2 3
      simp [mulQExt] at a1 a3 b3
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨h0, h1, h2⟩
      constructor <;> funext i <;> fin_cases i <;> simp [mulQExt, h0, h1, h2]
  · intro u h
    have h1 := h ![0, 1]
    have h2 := h ![1, 0]
    simp [mulQExt] at h1 h2
    funext i
    fin_cases i <;> simp <;> linarith
  · apply le_antisymm _ (ddle _)
    intro z hz
    rw [hmem] at hz
    have hw0 : (fun i j : Fin 2 => if i = 0 ∧ j = 1 then (1 : ℚ) else
        if i = 1 ∧ j = 0 then -2 else 0) ∈ quadDual relQExt := by
      rw [hmem]
      intro r hr
      unfold relQExt at hr
      induction hr using Submodule.span_induction with
      | mem v hv =>
        rcases hv with rfl | rfl | rfl <;> norm_num [quadPair]
      | zero => simp [quadPair]
      | add x y _ _ hx hy =>
        simp only [quadPair, Pi.add_apply] at hx hy ⊢
        linear_combination hx + hy
      | smul c x _ hx =>
        simp only [quadPair, Pi.smul_apply, smul_eq_mul] at hx ⊢
        linear_combination c * hx
    have h := hz _ hw0
    norm_num [quadPair] at h
    have e : z = z 0 0 • (fun i j : Fin 2 => if i = 0 ∧ j = 0 then (1 : ℚ) else 0) +
        z 1 1 • (fun i j : Fin 2 => if i = 1 ∧ j = 1 then (1 : ℚ) else 0) +
        z 1 0 • (fun i j : Fin 2 =>
          if i = 0 ∧ j = 1 then (2 : ℚ) else if i = 1 ∧ j = 0 then 1 else 0) := by
      funext i j
      fin_cases i <;> fin_cases j
      all_goals simp
      all_goals linarith
    rw [e]
    unfold relQExt
    exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · intro f h
    have h1 := congrFun (congrFun h ![1, 0]) 0
    have h2 := congrFun (congrFun h ![1, 0]) 1
    simp [mulQExtDual11] at h1 h2
    funext i
    fin_cases i <;> simp <;> linarith
  · intro g₁ g₂ h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [mulQExtDual11] at h0 h1 h2
    refine ⟨g₁ 0, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> simp <;> linarith
  · intro a b c
    funext i
    fin_cases i <;> simp [mulNonGor] <;> ring
  · intro a
    constructor <;> funext i <;> fin_cases i <;> simp [mulNonGor]
  · apply le_antisymm _ (ddle _)
    intro z hz
    rw [hmem] at hz
    have hw0 : (fun i j : Fin 2 => if i = 1 ∧ j = 0 then (1 : ℚ) else 0) ∈
        quadDual relNonGor := by
      rw [hmem]
      intro r hr
      unfold relNonGor at hr
      induction hr using Submodule.span_induction with
      | mem v hv =>
        rcases hv with rfl | rfl | rfl <;> norm_num [quadPair]
      | zero => simp [quadPair]
      | add x y _ _ hx hy =>
        simp only [quadPair, Pi.add_apply] at hx hy ⊢
        linear_combination hx + hy
      | smul c x _ hx =>
        simp only [quadPair, Pi.smul_apply, smul_eq_mul] at hx ⊢
        linear_combination c * hx
    have h := hz _ hw0
    norm_num [quadPair] at h
    have e : z = z 0 0 • (fun i j : Fin 2 => if i = 0 ∧ j = 0 then (1 : ℚ) else 0) +
        z 1 1 • (fun i j : Fin 2 => if i = 1 ∧ j = 1 then (1 : ℚ) else 0) +
        z 0 1 • (fun i j : Fin 2 => if i = 0 ∧ j = 1 then (1 : ℚ) else 0) := by
      funext i j
      fin_cases i <;> fin_cases j
      all_goals simp
      all_goals linarith
    rw [e]
    unfold relNonGor
    exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · intro v
    constructor
    · rintro ⟨h1, h2⟩
      have a1 := congrFun h1 1
      have b2 := congrFun h2 2
      have b3 := congrFun h2 3
      simp [mulNonGor] at a1 b2 b3
      refine ⟨?_, ?_⟩ <;> linarith
    · rintro ⟨h0, h1⟩
      constructor <;> funext i <;> fin_cases i <;> simp [mulNonGor, h0, h1]
  · refine ⟨![0, 1], ?_, ?_⟩
    · intro h
      have h1 := congrFun h 1
      simp at h1
    · intro x
      simp [mulNonGor]
  · refine ⟨0, ![0, 1], ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [mulNonGorDual11]
    · rintro ⟨f, h1, h2⟩
      have a := congrFun h1 0
      have b := congrFun h2 1
      simp at a b
      linarith
