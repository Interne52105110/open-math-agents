import OMAStatements.S_mo_406613
import Mathlib

/-!
Write S for the score and Z for the partition function. Each |S x| is at most M (the bound on the
couplings), and the scores sum to zero (flip one end of each edge). So Z is at least the number of
configurations, 2 ^ ((m+1)(n+1)), since exp t is at least t + 1. The entropy times log 2 equals the
average of log Z - S x under the Gibbs law: each term is nonnegative and at least N log 2 - M.
-/

theorem OMA.solution : type_of% @OMA.S_mo_406613.main := by
  intro m n β J
  dsimp only
  have hspin : ∀ b : Bool, |OMA.S_mo_406613.spin b| = 1 := by
    intro b
    cases b <;> simp [OMA.S_mo_406613.spin]
  have hSle : ∀ x, OMA.S_mo_406613.score β J x ≤
      |β| * ∑ e ∈ OMA.S_mo_406613.edges m n, |J e.1 e.2| := by
    intro x
    have h1 : |OMA.S_mo_406613.score β J x| ≤
        |β| * ∑ e ∈ OMA.S_mo_406613.edges m n, |J e.1 e.2| := by
      unfold OMA.S_mo_406613.score
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [abs_mul, abs_mul, hspin, hspin, mul_one, mul_one]
    exact (abs_le.mp h1).2
  have hedge : ∀ e ∈ OMA.S_mo_406613.edges m n,
      ∑ x : OMA.S_mo_406613.Site m n → Bool,
        OMA.S_mo_406613.spin (x e.1) * OMA.S_mo_406613.spin (x e.2) = 0 := by
    intro e he
    obtain ⟨u, v⟩ := e
    have hne : u ≠ v := by
      intro h
      simp only [OMA.S_mo_406613.edges, Finset.mem_filter, Finset.mem_univ, true_and] at he
      subst h
      rcases he with ⟨h1, -⟩ | ⟨-, h1⟩ <;> omega
    show ∑ x : OMA.S_mo_406613.Site m n → Bool,
      OMA.S_mo_406613.spin (x u) * OMA.S_mo_406613.spin (x v) = 0
    let φ : (OMA.S_mo_406613.Site m n → Bool) → (OMA.S_mo_406613.Site m n → Bool) :=
      fun x => Function.update x u (!x u)
    have hφ : Function.Involutive φ := by
      intro x
      funext w
      by_cases hw : w = u
      · rw [hw]
        simp [φ]
      · simp only [φ, Function.update_of_ne hw]
    have key : ∀ x, OMA.S_mo_406613.spin (φ x u) * OMA.S_mo_406613.spin (φ x v) =
        -(OMA.S_mo_406613.spin (x u) * OMA.S_mo_406613.spin (x v)) := by
      intro x
      have hv : φ x v = x v := Function.update_of_ne (Ne.symm hne) _ _
      have hu : φ x u = !x u := Function.update_self _ _ _
      rw [hu, hv]
      cases x u <;> cases x v <;> norm_num [OMA.S_mo_406613.spin]
    have h2 := Equiv.sum_comp (hφ.toPerm φ)
      (fun x => OMA.S_mo_406613.spin (x u) * OMA.S_mo_406613.spin (x v))
    simp only [Function.Involutive.coe_toPerm, key, Finset.sum_neg_distrib] at h2
    linarith
  have hS0 : ∑ x, OMA.S_mo_406613.score β J x = 0 := by
    unfold OMA.S_mo_406613.score
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h : ∀ e ∈ OMA.S_mo_406613.edges m n, ∑ x : OMA.S_mo_406613.Site m n → Bool,
        J e.1 e.2 * OMA.S_mo_406613.spin (x e.1) * OMA.S_mo_406613.spin (x e.2) = 0 := by
      intro e he
      simp only [mul_assoc]
      rw [← Finset.mul_sum, hedge e he, mul_zero]
    rw [Finset.sum_eq_zero h, mul_zero]
  set Z := ∑ y : OMA.S_mo_406613.Site m n → Bool, Real.exp (OMA.S_mo_406613.score β J y)
    with hZ
  have hZpos : 0 < Z := Finset.sum_pos (fun y _ => Real.exp_pos _) Finset.univ_nonempty
  have hZcard : (Fintype.card (OMA.S_mo_406613.Site m n → Bool) : ℝ) ≤ Z := by
    have h1 : ∑ y : OMA.S_mo_406613.Site m n → Bool, (OMA.S_mo_406613.score β J y + 1) ≤ Z :=
      Finset.sum_le_sum fun y _ => Real.add_one_le_exp _
    rw [Finset.sum_add_distrib, hS0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      zero_add] at h1
    exact h1
  have hlogcard : Real.log (Fintype.card (OMA.S_mo_406613.Site m n → Bool) : ℝ) =
      (((m+1)*(n+1) : ℕ) : ℝ) * Real.log 2 := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  have hlogZ : ((m+1 : ℕ) : ℝ) * ((n+1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log Z := by
    rw [← Nat.cast_mul, ← hlogcard]
    exact Real.log_le_log (by positivity) hZcard
  have hp : ∀ x, OMA.S_mo_406613.gibbs β J x = Real.exp (OMA.S_mo_406613.score β J x) / Z :=
    fun x => rfl
  have hH : -∑ x, OMA.S_mo_406613.gibbs β J x * (Real.log (OMA.S_mo_406613.gibbs β J x) /
      Real.log 2) = (∑ x, OMA.S_mo_406613.gibbs β J x *
        (Real.log Z - OMA.S_mo_406613.score β J x)) / Real.log 2 := by
    rw [Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hp x, Real.log_div (Real.exp_pos _).ne' hZpos.ne', Real.log_exp]
    ring
  rw [hH]
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpnn : ∀ x, 0 ≤ OMA.S_mo_406613.gibbs β J x := fun x => by
    rw [hp x]
    exact div_nonneg (Real.exp_pos _).le hZpos.le
  have hpsum : ∑ x, OMA.S_mo_406613.gibbs β J x = 1 := by
    simp only [hp]
    rw [← Finset.sum_div]
    exact div_self hZpos.ne'
  apply max_le
  · refine div_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (hpnn x) ?_) hL.le
    have h1 : Real.exp (OMA.S_mo_406613.score β J x) ≤ Z :=
      Finset.single_le_sum (f := fun y => Real.exp (OMA.S_mo_406613.score β J y))
        (fun y _ => (Real.exp_pos _).le) (Finset.mem_univ x)
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    linarith
  · rw [le_div_iff₀ hL]
    have h3 : ∑ x, OMA.S_mo_406613.gibbs β J x *
        (((m+1 : ℕ) : ℝ) * ((n+1 : ℕ) : ℝ) * Real.log 2 -
          |β| * ∑ e ∈ OMA.S_mo_406613.edges m n, |J e.1 e.2|) ≤
        ∑ x, OMA.S_mo_406613.gibbs β J x * (Real.log Z - OMA.S_mo_406613.score β J x) :=
      Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (by linarith [hSle x]) (hpnn x)
    rw [← Finset.sum_mul, hpsum, one_mul] at h3
    rw [sub_mul, div_mul_cancel₀ _ hL.ne']
    linarith
