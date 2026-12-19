import OMAStatements.S_mo_196477
import Mathlib

/-!
Every SCC object is consistently cocomplete. Transported along an equivalence with Hilb, the
countable diagram constantly equal to the Hilbert space C (which has a cocone) would have a
coproduct in Hilb. But Hilb with bounded maps has no such coproduct: with injections i_n, the
maps n (|i_n| + 1) id : C -> C would factor through one bounded map u, forcing
n (|i_n| + 1) <= |u| |i_n|, which fails for n > |u|.
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_196477.main := by
  rintro _ _ c - ⟨e⟩
  let H1 : OMA.S_mo_196477.Hilb := OMA.S_mo_196477.Hilb.mk ℂ
  let F : ℕ → OMA.S_mo_196477.Hilb := fun _ => H1
  have h1 : HasColimit (Discrete.functor F ⋙ e.inverse) :=
    c.pt.consistent (Cat.of (Discrete ℕ)) (Discrete.functor F ⋙ e.inverse)
      ⟨e.inverse.mapCocone (Cofan.mk H1 (fun _ => 𝟙 H1))⟩
  have h2 : HasCoproduct F :=
    hasColimit_of_iso (Functor.associator (Discrete.functor F) e.inverse e.functor ≪≫
      Functor.isoWhiskerLeft (Discrete.functor F) e.counitIso ≪≫
      Functor.rightUnitor (Discrete.functor F)).symm
  let ι : ℕ → (ℂ →L[ℂ] (∐ F).carrier) := fun n => Sigma.ι F n
  let r : ℕ → ℝ := fun n => (n : ℝ) * (‖ι n‖ + 1)
  let p : ∀ n : ℕ, F n ⟶ H1 := fun n =>
    (((r n : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ : ℂ →L[ℂ] ℂ)
  let u : (∐ F).carrier →L[ℂ] ℂ := Sigma.desc p
  have hcomp : ∀ n, u.comp (ι n) = ((r n : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ :=
    fun n => Sigma.ι_desc p n
  obtain ⟨n, hn⟩ := exists_nat_gt ‖u‖
  have key := ContinuousLinearMap.opNorm_comp_le u (ι n)
  have hr : 0 ≤ r n := by positivity
  rw [hcomp n, norm_smul, ContinuousLinearMap.norm_id, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hr] at key
  have hι := norm_nonneg (ι n)
  have hu := norm_nonneg u
  have hm := mul_le_mul_of_nonneg_right hn.le hι
  have hrn : r n = (n : ℝ) * (‖ι n‖ + 1) := rfl
  nlinarith
