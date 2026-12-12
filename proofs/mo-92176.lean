import OMAStatements.S_mo_92176
import Mathlib

/-!
Part 1: by induction on the tree, the set of outputs of a tree of depth `R` has at most
`2 ^ (m * R)` elements; a correct protocol outputs every permutation.
Part 2: `x ^ n / n! ≤ exp x` at `x = n`.
Part 3: combine both and take logarithms.
-/

theorem OMA.solution : type_of% @OMA.S_mo_92176.main := by
  have key : ∀ (m R : ℕ) (T : OMA.S_mo_92176.ParallelTree m R),
      (Finset.univ.image (fun σ => OMA.S_mo_92176.evalTree T σ)).card ≤ 2 ^ (m * R) := by
    intro m R T
    induction T with
    | leaf out =>
      rw [Nat.mul_zero, pow_zero, Finset.card_le_one]
      intro a ha b hb
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hb
      rfl
    | @node R' pairs next ih =>
      calc (Finset.univ.image
              (fun σ => OMA.S_mo_92176.evalTree (OMA.S_mo_92176.ParallelTree.node pairs next) σ)).card
          ≤ (Finset.univ.biUnion (fun b : Fin m → Bool =>
              Finset.univ.image (fun σ => OMA.S_mo_92176.evalTree (next b) σ))).card := by
            apply Finset.card_le_card
            intro x hx
            obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hx
            exact Finset.mem_biUnion.mpr ⟨(fun i => decide (σ (pairs i).1 < σ (pairs i).2)),
              Finset.mem_univ _, Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩⟩
        _ ≤ ∑ b : Fin m → Bool,
              (Finset.univ.image (fun σ => OMA.S_mo_92176.evalTree (next b) σ)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _b : Fin m → Bool, 2 ^ (m * R') := Finset.sum_le_sum (fun b _ => ih b)
        _ = 2 ^ (m * (R' + 1)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, smul_eq_mul]
            ring
  have part1 : ∀ (m R : ℕ) (T : OMA.S_mo_92176.ParallelTree m R),
      (∀ σ : Equiv.Perm (Fin (2 * m)), OMA.S_mo_92176.evalTree T σ = σ) →
      (2 * m).factorial ≤ 2 ^ (m * R) := by
    intro m R T hT
    have h1 : Finset.univ.image (fun σ => OMA.S_mo_92176.evalTree T σ) = Finset.univ :=
      Finset.eq_univ_of_forall (fun σ => Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, hT σ⟩)
    have h2 := key m R T
    rw [h1, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h2
    exact h2
  have part2 : ∀ n : ℕ, ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
    intro n
    have h := Real.pow_div_factorial_le_exp (x := (n : ℝ)) (Nat.cast_nonneg n) n
    have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have he : (0 : ℝ) < Real.exp 1 ^ n := pow_pos (Real.exp_pos 1) n
    rw [div_le_iff₀ hf, ← Real.exp_one_pow] at h
    rw [div_pow, div_le_iff₀ he]
    linarith
  refine ⟨part1, part2, ?_⟩
  intro m R T hm1 hT
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have h2m : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m)
  have hA := part2 (2 * m)
  have hB : ((2 * m).factorial : ℝ) ≤ (2 : ℝ) ^ (m * R) := by exact_mod_cast part1 m R T hT
  have hpos : 0 < ((2 * m : ℕ) : ℝ) / Real.exp 1 := div_pos h2m (Real.exp_pos 1)
  have hC := Real.log_le_log (pow_pos hpos _) (hA.trans hB)
  rw [Real.log_pow, Real.log_pow, Real.log_div h2m.ne' (Real.exp_pos 1).ne', Real.log_exp] at hC
  push_cast at hC
  have hE : 2 * (Real.log (2 * (m : ℝ)) / Real.log 2) - 2 / Real.log 2
      = (2 * Real.log (2 * (m : ℝ)) - 2) / Real.log 2 := by ring
  rw [hE, div_le_iff₀ hlog2]
  have hD : (m : ℝ) * (2 * Real.log (2 * (m : ℝ)) - 2) ≤ (m : ℝ) * ((R : ℝ) * Real.log 2) := by
    linarith
  exact le_of_mul_le_mul_left hD hm
