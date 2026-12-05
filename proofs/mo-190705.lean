import OMAStatements.S_mo_190705
import Mathlib

/-!
H n is the subgroup of elements whose torus component is killed by n!. It is a subgroup since
the action is by group automorphisms, the sequence is monotone since n! divides m! for n ≤ m,
and it is finite since the n!-torsion of the circle is finite. Every point of the circle is
within 1/n! of an n!-torsion point (round down a lift), which gives the approximation.
-/

open OMA.S_mo_190705 in
theorem OMA.solution : type_of% @OMA.S_mo_190705.main := by
  intro d F _ _ φ
  let H : ℕ → Subgroup (SemidirectProduct (Torus d) F φ) := fun n =>
    { carrier := {s | s.left ^ n.factorial = 1}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb
        have ha' : a.left ^ n.factorial = 1 := ha
        have hb' : b.left ^ n.factorial = 1 := hb
        show (a * b).left ^ n.factorial = 1
        rw [SemidirectProduct.mul_left, mul_pow, ← map_pow, ha', hb', map_one, one_mul]
      inv_mem' := by
        intro a ha
        have ha' : a.left ^ n.factorial = 1 := ha
        show a⁻¹.left ^ n.factorial = 1
        rw [SemidirectProduct.inv_left, ← map_pow, inv_pow, ha', inv_one, map_one] }
  refine ⟨H, ?_, ?_, ?_⟩
  · intro n m hnm s hs
    have hs' : s.left ^ n.factorial = 1 := hs
    obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial hnm
    show s.left ^ m.factorial = 1
    rw [hk, pow_mul, hs', one_pow]
  · intro n
    have hN := Nat.factorial_pos n
    have hT : {a : Torus d | a ^ n.factorial = 1}.Finite := by
      refine ((Set.Finite.pi (t := fun _ : Fin d => {u : AddCircle (1 : ℝ) | n.factorial • u = 0})
        fun _ => AddCircle.finite_torsion (1 : ℝ) hN).preimage
        Multiplicative.toAdd.injective.injOn).subset ?_
      intro a ha i _
      have h1 := congrArg (fun x : Torus d => Multiplicative.toAdd x i) (show a ^ n.factorial = 1 from ha)
      show n.factorial • Multiplicative.toAdd a i = 0
      simpa using h1
    have := hT.to_subtype
    refine Finite.of_injective (fun s : H n =>
      ((⟨s.val.left, s.property⟩ : {a : Torus d | a ^ n.factorial = 1}), s.val.right)) ?_
    intro x y hxy
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at hxy
    exact Subtype.ext (SemidirectProduct.ext hxy.1 hxy.2)
  · intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine ⟨k + 1, fun n hn g => ?_⟩
    have hN := Nat.factorial_pos n
    have hNk : ((k : ℝ) + 1) ≤ (n.factorial : ℝ) := by
      exact_mod_cast hn.trans (Nat.self_le_factorial n)
    have hpos : (0 : ℝ) < n.factorial := by exact_mod_cast hN
    have hlt : 1 / (n.factorial : ℝ) < ε :=
      lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hNk) hk
    have C : ∀ u : AddCircle (1 : ℝ), ∃ u' : AddCircle (1 : ℝ),
        n.factorial • u' = 0 ∧ dist u' u < ε := by
      intro u
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective u
      refine ⟨(((⌊(n.factorial : ℝ) * t⌋ : ℤ) : ℝ) / n.factorial : ℝ), ?_, ?_⟩
      · rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hpos.ne',
          AddCircle.coe_eq_zero_iff]
        exact ⟨⌊(n.factorial : ℝ) * t⌋, by simp⟩
      · rw [dist_eq_norm, ← AddCircle.coe_sub]
        refine lt_of_le_of_lt QuotientAddGroup.norm_mk_le_norm (lt_of_lt_of_le ?_ hlt.le)
        have key1 : (n.factorial : ℝ) * ((⌊(n.factorial : ℝ) * t⌋ : ℝ) / n.factorial - t) ≤ 0 := by
          rw [mul_sub, mul_div_cancel₀ _ hpos.ne']
          linarith [Int.floor_le ((n.factorial : ℝ) * t)]
        have key2 : (n.factorial : ℝ) * (t - (⌊(n.factorial : ℝ) * t⌋ : ℝ) / n.factorial) < 1 := by
          rw [mul_sub, mul_div_cancel₀ _ hpos.ne']
          linarith [Int.lt_floor_add_one ((n.factorial : ℝ) * t)]
        rw [Real.norm_eq_abs, abs_sub_lt_iff]
        constructor
        · rw [lt_div_iff₀ hpos]
          linarith
        · rw [lt_div_iff₀ hpos]
          linarith
    choose a' ha' hd' using fun i => C (Multiplicative.toAdd g.left i)
    refine ⟨⟨⟨Multiplicative.ofAdd a', g.right⟩, ?_⟩, rfl, ?_⟩
    · show Multiplicative.ofAdd a' ^ n.factorial = 1
      rw [← ofAdd_nsmul]
      exact congrArg Multiplicative.ofAdd (funext ha')
    · show dist a' (Multiplicative.toAdd g.left) < ε
      exact (dist_pi_lt_iff hε).2 hd'
