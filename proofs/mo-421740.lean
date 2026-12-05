import OMAStatements.S_mo_421740
import Mathlib

/-!
Counterexample: the trivial square-zero extension `R = ℚ ⊕ V` with `V = ℕ →₀ ℚ`.
An element with nonzero first component is a unit, so a proper ideal lies in `0 ⊕ V`, where
`R` acts through `ℚ`. Hence a finitely generated proper ideal is a finite-dimensional
ℚ-subspace, and a descending chain of such ideals stabilises (finrank argument).
But the ideals `{x | x.fst = 0, x.snd i = 0 for i < n}` form a strictly descending chain,
so `R` is not Artinian.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_421740.main) := by
  intro h
  have hA : ∀ (J : Ideal (TrivSqZeroExt ℚ (ℕ →₀ ℚ))), J ≠ ⊤ → ∀ x ∈ J, x.fst = 0 := by
    intro J hJ x hx
    by_contra hne
    exact hJ (Ideal.eq_top_of_isUnit_mem J hx
      (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (Ne.isUnit hne)))
  have hmul : ∀ r x : TrivSqZeroExt ℚ (ℕ →₀ ℚ), x.fst = 0 → r * x = r.fst • x := by
    intro r x hx
    ext
    · simp [hx]
    · simp [hx]
  have hart := h (TrivSqZeroExt ℚ (ℕ →₀ ℚ)) (by
    intro I hI hfg
    by_cases hall : ∀ n, I n = ⊤
    · exact ⟨0, fun m _ => by rw [hall m, hall 0]⟩
    obtain ⟨N, hN⟩ := not_forall.mp hall
    obtain ⟨S, hS⟩ := hfg N
    have hK : (I N).restrictScalars ℚ
        = Submodule.span ℚ (S : Set (TrivSqZeroExt ℚ (ℕ →₀ ℚ))) := by
      apply le_antisymm
      · intro x hx
        rw [Submodule.restrictScalars_mem, ← hS] at hx
        induction hx using Submodule.span_induction with
        | mem y hy => exact Submodule.subset_span hy
        | zero => exact Submodule.zero_mem _
        | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
        | smul a y hy ih =>
          have hy' : y ∈ I N := by rw [← hS]; exact hy
          rw [smul_eq_mul, hmul a y (hA _ hN y hy')]
          exact Submodule.smul_mem _ _ ih
      · rw [Submodule.span_le]
        intro y hy
        rw [SetLike.mem_coe, Submodule.restrictScalars_mem, ← hS]
        exact Submodule.subset_span hy
    have hfin : FiniteDimensional ℚ ((I N).restrictScalars ℚ) := by
      rw [hK]
      infer_instance
    have hle : ∀ n, (I (N + n)).restrictScalars ℚ ≤ (I N).restrictScalars ℚ :=
      fun n _ hx => hI (Nat.le_add_right N n) hx
    let d : ℕ → ℕ := fun n => Module.finrank ℚ ((I (N + n)).restrictScalars ℚ)
    obtain ⟨n0, hn0⟩ := Nat.sInf_mem (Set.range_nonempty d)
    refine ⟨N + n0, fun m hm => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right N n0) hm)
    have hk : N + n0 ≤ N + k := hm
    have hsub : (I (N + k)).restrictScalars ℚ ≤ (I (N + n0)).restrictScalars ℚ :=
      fun _ hx => hI hk hx
    have : FiniteDimensional ℚ ((I (N + n0)).restrictScalars ℚ) :=
      Submodule.finiteDimensional_of_le (hle n0)
    have : FiniteDimensional ℚ ((I (N + k)).restrictScalars ℚ) :=
      Submodule.finiteDimensional_of_le (hle k)
    have hdk : d n0 ≤ d k := by
      rw [hn0]
      exact Nat.sInf_le ⟨k, rfl⟩
    have heq := Submodule.eq_of_le_of_finrank_eq hsub
      (le_antisymm (Submodule.finrank_mono hsub) hdk)
    ext x
    rw [← Submodule.restrictScalars_mem ℚ, heq, Submodule.restrictScalars_mem])
  let J : ℕ → Ideal (TrivSqZeroExt ℚ (ℕ →₀ ℚ)) := fun n =>
    { carrier := {x | x.fst = 0 ∧ ∀ i < n, x.snd i = 0}
      add_mem' := by
        rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
        show (x + y).fst = 0 ∧ ∀ i < n, (x + y).snd i = 0
        exact ⟨by simp [hx1, hy1], fun i hi => by simp [hx2 i hi, hy2 i hi]⟩
      zero_mem' := by
        show (0 : TrivSqZeroExt ℚ (ℕ →₀ ℚ)).fst = 0 ∧
          ∀ i < n, (0 : TrivSqZeroExt ℚ (ℕ →₀ ℚ)).snd i = 0
        exact ⟨by simp, fun i _ => by simp⟩
      smul_mem' := by
        rintro r x ⟨hx1, hx2⟩
        rw [smul_eq_mul, hmul r x hx1]
        show (r.fst • x).fst = 0 ∧ ∀ i < n, (r.fst • x).snd i = 0
        exact ⟨by simp [hx1], fun i hi => by simp [hx2 i hi]⟩ }
  have hmem : ∀ n x, x ∈ J n ↔ x.fst = 0 ∧ ∀ i < n, x.snd i = 0 := fun _ _ => Iff.rfl
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes
    (⟨fun n => OrderDual.toDual (J n), fun a b hab => OrderDual.toDual_le_toDual.mpr
      (fun x hx => (hmem a x).mpr ⟨((hmem b x).mp hx).1,
        fun i hi => ((hmem b x).mp hx).2 i (lt_of_lt_of_le hi hab)⟩)⟩ :
      ℕ →o (Ideal (TrivSqZeroExt ℚ (ℕ →₀ ℚ)))ᵒᵈ)
  have e : J n = J (n + 1) := hn (n + 1) (Nat.le_succ n)
  have hx : TrivSqZeroExt.inr (Finsupp.single n (1 : ℚ)) ∈ J n := by
    refine (hmem n _).mpr ⟨by simp, fun i hi => ?_⟩
    rw [TrivSqZeroExt.snd_inr, Finsupp.single_apply, if_neg hi.ne']
  rw [e, hmem] at hx
  have h1 := hx.2 n (Nat.lt_succ_self n)
  simp at h1
