import OMAStatements.S_mo_188670
import Mathlib

/-!
Each component injects the nonzero eigenspace into its partner.
Rank-nullity leaves only an endpoint term in the alternating sum.
Group states by weight, then split the state sum into consecutive pairs.
-/

open OMA.S_mo_188670 LinearMap in
theorem OMA.solution : type_of% @OMA.S_mo_188670.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ V W _ _ _ _ _ _ A B
    constructor
    · intro l hl
      have aux {U T : Type} [AddCommGroup U] [Module K U] [Module.Finite K U]
          [AddCommGroup T] [Module K T] [Module.Finite K T]
          (f : U →ₗ[K] T) (g : T →ₗ[K] U) :
          Module.finrank K (ker (g.comp f - l • LinearMap.id)) ≤
          Module.finrank K (ker (f.comp g - l • LinearMap.id)) := by
        let E := ker (g.comp f - l • LinearMap.id)
        have eq (x : E) : g (f x) = l • (x : U) := by
          have hx := x.property
          rw [mem_ker] at hx
          exact sub_eq_zero.mp (show g (f x) - l • (x : U) = 0 from hx)
        let F : E →ₗ[K] ker (f.comp g - l • LinearMap.id) :=
          (f.comp E.subtype).codRestrict _ (fun x => by
            rw [mem_ker]
            change f (g (f x)) - l • f x = 0
            rw [eq, map_smul, sub_self])
        apply LinearMap.finrank_le_finrank_of_injective (f := F)
        intro x y h
        have h' : f x = f y := congrArg Subtype.val h
        apply Subtype.ext
        have h'' := congrArg g h'
        rw [eq,eq] at h''
        exact smul_right_injective _ hl h''
      exact le_antisymm (aux A B) (aux B A)
    · intro h
      have := A.finrank_range_add_finrank_ker
      have := B.finrank_range_add_finrank_ker
      omega
  · intro K _ n C _ _ _ d hd
    let a (r : ℕ) : ℤ := Module.finrank K (C r)
    let b (r : ℕ) : ℤ := Module.finrank K (range (d r))
    let c (r : ℕ) : ℤ := Module.finrank K (ker (d r))
    have eq (r : ℕ) : a r = b r + c r := by
      unfold a b c
      exact_mod_cast (d r).finrank_range_add_finrank_ker.symm
    have aux (m : ℕ) :
        intSum (fun r => (-1 : ℤ)^r * a r) (m+1) =
        intSum (fun r => (-1 : ℤ)^r * (c r - if r = 0 then 0 else b (r-1))) (m+1)
          + (-1 : ℤ)^m * b m := by
      induction m with
      | zero => simp [intSum, eq, add_comm]
      | succ m ih =>
        have step (f : ℕ → ℤ) : intSum f (m+1+1) = intSum f (m+1) + f (m+1) := rfl
        rw [step, step, ih, eq (m+1)]
        simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, pow_succ]
        ring
    have bn : b n = 0 := by simp [b, hd]
    have h := aux n
    rw [bn, mul_zero, add_zero] at h
    exact h
  · intro n u M q
    have sums (f : ℕ → ℤ) (m : ℕ) : intSum f m = ∑ i ∈ Finset.range m, f i := by
      induction m with
      | zero => simp [intSum]
      | succ m ih => rw [intSum, ih, Finset.sum_range_succ]
    have bound (m s : ℕ) : popcount m s ≤ m := by
      induction m generalizing s with
      | zero => simp [popcount]
      | succ m ih => rw [popcount]; have := ih (s/2); omega
    simp only [khovanovGradDim, kauffmanBracket, sums, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_eq_single_of_mem (popcount n s)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (bound n s)))]
    · simp [mul_assoc]
    · intro r _ h
      simp [Ne.symm h]
  · intro n u M q
    have pair (f : ℕ → ℤ) (m : ℕ) :
        intSum f (2*m) = intSum (fun i => f (2*i) + f (2*i+1)) m := by
      induction m with
      | zero => simp [intSum]
      | succ m ih =>
        rw [Nat.mul_succ]
        change (intSum f (2*m) + f (2*m)) + f (2*m+1) =
          intSum (fun i => f (2*i) + f (2*i+1)) m + (f (2*m) + f (2*m+1))
        rw [ih, add_assoc]
    have dist (f g : ℕ → ℤ) (m : ℕ) :
        intSum (fun i => f i - q * g i) m = intSum f m - q * intSum g m := by
      induction m with
      | zero => simp [intSum]
      | succ m ih => simp only [intSum, ih]; ring
    unfold kauffmanBracket
    rw [pow_succ' (2 : ℕ) n, pair, ← dist]
    congr 1
    funext i
    simp only [popcount]
    rw [show 2*i%2 = 0 by omega, show 2*i/2 = i by omega,
      show (2*i+1)%2 = 1 by omega, show (2*i+1)/2 = i by omega]
    simp only [zero_add, add_assoc, pow_add, pow_one]
    ring
