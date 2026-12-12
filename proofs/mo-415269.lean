import OMAStatements.S_mo_415269
import Mathlib

/-!
Pair functions by summing their products on representatives.
Restrict a function to one coset to test nondegeneracy. Translation
permutes the cosets and the squared character removes the representative choice.
-/

open OMA.S_mo_415269 in
theorem OMA.solution : type_of% @OMA.S_mo_415269.main := by
  classical
  intro G _ H _ k _ χ hχ
  let Q := Quotient (rightCosetSetoid G H)
  let π : G → Q := Quotient.mk (rightCosetSetoid G H)
  let V := IndRep G H k χ
  have rep (q : Q) : π q.out = q := Quotient.out_eq q
  have rel (x y : G) (e : π x = π y) : ∃ h : H, h.val * x = y := Quotient.exact e
  have act (h : H) (x : G) : π (h.val * x) = π x :=
    Eq.symm (Quotient.sound (show (rightCosetSetoid G H).r x (h.val*x) from ⟨h,rfl⟩))
  let ev : V →ₗ[k] (Q → k) :=
    { toFun := fun f q => f.val q.out
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have ie : Function.Injective ev := by
    intro a b e
    apply Subtype.ext
    funext x
    obtain ⟨h, hh⟩ := rel _ _ (rep (π x))
    have eq : a.val (π x).out = b.val (π x).out := congrFun e (π x)
    calc
      _ = χ h * a.val (π x).out := (congrArg a.val hh.symm).trans (a.property h (π x).out)
      _ = χ h * b.val (π x).out := by rw [eq]
      _ = _ := (b.property h (π x).out).symm.trans (congrArg b.val hh)
  have fd : FiniteDimensional k V := FiniteDimensional.of_injective ev ie
  let B : V →ₗ[k] V →ₗ[k] k := LinearMap.mk₂ k
    (fun a b : V => ∑ q : Q, ev a q * ev b q)
    (by intros; simp [add_mul, Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum, mul_assoc])
    (by intros; simp [mul_add, Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum, mul_left_comm])
  have inj : Function.Injective B := by
    suffices hz : ∀ a, B a = 0 → a = 0 by
      intro a b e
      exact sub_eq_zero.mp (hz _ (by rw [map_sub, e, sub_self]))
    intro a ha
    apply ie
    funext q
    let b : V := ⟨fun x => if π x = q then a.val x else 0, by
      intro h x
      dsimp only
      rw [act, a.property h x, mul_ite, mul_zero]⟩
    have eq : (∑ i : Q, ev a i * ev b i) = 0 := DFunLike.congr_fun ha b
    have eb (i : Q) : ev b i = if i = q then ev a i else 0 := by
      change (if π i.out = q then a.val i.out else 0) = _
      rw [rep]
      rfl
    rw [Finset.sum_eq_single q] at eq
    · rw [eb, if_pos rfl] at eq
      exact mul_self_eq_zero.mp eq
    · intro i _ hi
      rw [eb, if_neg hi, mul_zero]
    · simp
  have bij : Function.Bijective B := ⟨inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (show Module.finrank k V = Module.finrank k (V →ₗ[k] k) by
        exact Subspace.dual_finrank_eq.symm)).mp inj⟩
  refine ⟨LinearEquiv.ofBijective B bij, ?_⟩
  intro g a b
  let tr (u : G) (q : Q) := π (q.out * u)
  have inv (u : G) (q : Q) : tr u⁻¹ (tr u q) = q := by
    obtain ⟨h, hh⟩ := rel _ _ (rep (π (q.out * u))).symm
    change π ((π (q.out * u)).out * u⁻¹) = q
    rw [← hh, mul_assoc, mul_inv_cancel_right, act, rep]
  let E : Q ≃ Q := ⟨tr g, tr g⁻¹, inv g, fun q => by simpa using inv g⁻¹ q⟩
  change (∑ q : Q, a.val (q.out * g) * b.val q.out) =
    ∑ q : Q, a.val q.out * b.val (q.out * g⁻¹)
  apply Fintype.sum_equiv E
  intro q
  obtain ⟨h, hh⟩ := rel _ _ (rep (π (q.out * g))).symm
  change a.val (q.out*g) * b.val q.out =
    a.val (π (q.out*g)).out * b.val ((π (q.out*g)).out * g⁻¹)
  conv_rhs =>
    rw [← hh, mul_assoc, mul_inv_cancel_right, a.property, b.property,
      mul_mul_mul_comm, hχ, one_mul]
