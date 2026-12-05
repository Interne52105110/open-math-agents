import OMAStatements.S_arxiv_2301_05329
import Mathlib

/-!
The map `(a, b) ↦ a n + b m` is a bijection `ZMod m × ZMod n → ZMod (m n)`. Under the Chinese
remainder map it goes to `(a n, b m)`, so `χ (a n + b m) = χ₁ a χ₁ n χ₂ b χ₂ m`, and the standard
additive character splits as `e((a n + b m)/(m n)) = e(a/m) e(b/n)`. Reindexing the Gauss sum of
`χ` along this bijection gives the product formula (primitivity is not needed).
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_05329.main := by
  intro m n _ _ _ h χ₁ χ₂ χ _ _ _ hprod
  obtain ⟨e, he⟩ : ∃ e : ZMod m × ZMod n → ZMod (m * n),
      ∀ ab, e ab = ((ab.1.val * n + ab.2.val * m : ℕ) : ZMod (m * n)) := ⟨_, fun _ => rfl⟩
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hcr : ∀ ab, ZMod.chineseRemainder h (e ab) = ((ab.1 * n : ZMod m), (ab.2 * m : ZMod n)) := by
    intro ab
    rw [he, map_natCast]
    ext <;> simp
  have hinj : Function.Injective e := by
    intro x y hxy
    have hc := congrArg (ZMod.chineseRemainder h) hxy
    rw [hcr, hcr, Prod.mk.injEq] at hc
    have u1 : IsUnit (n : ZMod m) := (ZMod.unitOfCoprime n h.symm).isUnit
    have u2 : IsUnit (m : ZMod n) := (ZMod.unitOfCoprime m h).isUnit
    exact Prod.ext (u1.mul_left_inj.mp hc.1) (u2.mul_left_inj.mp hc.2)
  have hbij : Function.Bijective e :=
    (Fintype.bijective_iff_injective_and_card e).mpr ⟨hinj, by simp [ZMod.card]⟩
  have hψ : ∀ (a : ZMod m) (b : ZMod n), (ZMod.stdAddChar (e (a, b)) : ℂ) =
      ZMod.stdAddChar a * ZMod.stdAddChar b := by
    intro a b
    rw [he, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply,
      ZMod.toCircle_natCast, ZMod.toCircle_apply, ZMod.toCircle_apply, ← Complex.exp_add]
    congr 1
    rw [div_add_div _ _ hm hn]
    push_cast
    ring
  simp only [gaussSum]
  refine (hbij.sum_comp (fun x => χ x * ZMod.stdAddChar x)).symm.trans ?_
  rw [Fintype.sum_prod_type, mul_assoc (χ₂ (m : ZMod n) * χ₁ (n : ZMod m)), Finset.sum_mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  show χ (e (a, b)) * ZMod.stdAddChar (e (a, b)) = _
  rw [hprod, hcr, map_mul, map_mul, hψ a b]
  ring
