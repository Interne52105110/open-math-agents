import OMAStatements.S_mo_376654
import Mathlib

/-!
Differentiate the reciprocal first, then induct on the power.
Use the real inner product rule and substitute the two evolution identities.
-/

theorem OMA.solution : type_of% @OMA.S_mo_376654.main := by
  intro E _ _ k r R t lam T dT lapT Q lapNormSq gradNormSq hn hl ht
  have hi : HasDerivAt (fun s => (lam s)⁻¹) ((R - r) * (lam t)⁻¹) t := by
    convert! hl.inv hn using 1
    field_simp
    ring
  have hp (m : ℕ) : HasDerivAt (fun s => (lam s)⁻¹ ^ m)
      ((m : ℝ) * (R - r) * (lam t)⁻¹ ^ m) t := by
    induction m with
    | zero => simpa using (hasDerivAt_const t (1 : ℝ))
    | succ m ih =>
      simp only [pow_succ, Nat.cast_succ]
      convert! ih.mul hi using 1
      ring
  have hd : HasDerivAt (fun s => (lam s)⁻¹ ^ k * inner ℝ (T s) (T s))
      ((k : ℝ) * (R - r) * ((lam t)⁻¹ ^ k * inner ℝ (T t) (T t)) +
        2 * ((lam t)⁻¹ ^ k * inner ℝ dT (T t))) t := by
    convert! (hp k).mul (ht.inner ℝ ht) using 1
    rw [real_inner_comm (T t) dT]
    ring
  refine ⟨hd, ?_⟩
  intro he hb
  convert! hd using 1
  rw [hb, he, inner_add_left, inner_sub_left, real_inner_smul_left]
  ring
