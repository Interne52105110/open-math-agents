import OMAStatements.S_mo_215178
import Mathlib

/-!
In a T1 space the class of 1 would be a closed point, so its preimage in the simplex would be
closed. That preimage contains every point (1/2)^n, since each point is identified with its half,
hence it would contain the limit 0. But the relation identifies 0 only with points equal to 0,
so the classes of 0 and 1 differ.
-/

open OMA.S_mo_215178 in
theorem OMA.solution : type_of% @OMA.S_mo_215178.main := by
  intro hT1
  have h1mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hpow : ∀ n : ℕ, ((1 / 2 : ℝ) ^ n) ∈ Set.Icc (0 : ℝ) 1 := fun n =>
    ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hrel : ∀ n : ℕ, Quot.mk RelationOnSimplex (⟨(1 / 2 : ℝ) ^ n, hpow n⟩ : Simplex) =
      Quot.mk RelationOnSimplex (⟨1, h1mem⟩ : Simplex) := by
    intro n
    induction n with
    | zero => exact congrArg (Quot.mk RelationOnSimplex) (Subtype.ext (pow_zero (1 / 2 : ℝ)))
    | succ n ih =>
      rw [← ih]
      symm
      apply Quot.sound
      show half ⟨(1 / 2 : ℝ) ^ n, hpow n⟩ = ⟨(1 / 2 : ℝ) ^ (n + 1), hpow (n + 1)⟩
      apply Subtype.ext
      show (1 / 2 : ℝ) ^ n / 2 = (1 / 2 : ℝ) ^ (n + 1)
      rw [pow_succ]
      ring
  have hA : IsClosed ((Quot.mk RelationOnSimplex) ⁻¹'
      ({Quot.mk RelationOnSimplex (⟨1, h1mem⟩ : Simplex)} : Set Coequalizer)) :=
    isClosed_singleton.preimage continuous_quot_mk
  have hlim : Filter.Tendsto (fun n : ℕ => (⟨(1 / 2 : ℝ) ^ n, hpow n⟩ : Simplex)) Filter.atTop
      (nhds (⟨0, h0mem⟩ : Simplex)) := by
    rw [tendsto_subtype_rng]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h0 : Quot.mk RelationOnSimplex (⟨0, h0mem⟩ : Simplex) =
      Quot.mk RelationOnSimplex (⟨1, h1mem⟩ : Simplex) :=
    hA.mem_of_tendsto hlim (Filter.Eventually.of_forall hrel)
  have hf : ∀ a b : Simplex, RelationOnSimplex a b → (a.1 = 0) = (b.1 = 0) := by
    intro a b hab
    have hab' : half a = b := hab
    have hb : b.1 = a.1 / 2 := (congrArg Subtype.val hab').symm
    apply propext
    constructor
    · intro h
      rw [hb, h]
      norm_num
    · intro h
      rw [hb] at h
      linarith
  have hprop : ((0 : ℝ) = 0) = ((1 : ℝ) = 0) :=
    congrArg (Quot.lift (fun x : Simplex => x.1 = 0) hf) h0
  exact one_ne_zero (hprop.mp rfl)
