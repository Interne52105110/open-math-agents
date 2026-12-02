import OMAStatements.S_arxiv_2212_08797
import Mathlib

/-!
Let `K` be the kernel of `A`. For every `w`, `pseudoinverse A (A w)` is the orthogonal projection
of `w` onto `Kᗮ`: the restriction of `A` to `Kᗮ` is injective, and the projection of `w` onto `Kᗮ`
has the same image as `w`. With `w := x - solution`, the left side becomes the squared norm of the
projection of `w` onto `K`, and the identity is Pythagoras for `w` split along `K` and `Kᗮ`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_08797.main := by
  intro E F _ _ _ _ _ _ A b x solution hsol
  have key : ∀ w : E, OMA.S_arxiv_2212_08797.pseudoinverse A (A w) =
      (LinearMap.ker A)ᗮ.starProjection w := by
    intro w
    have hinj : Function.Injective (fun z : (LinearMap.ker A)ᗮ => A z) := by
      intro z₁ z₂ h
      have h1 : ((z₁ : E) - z₂) ∈ LinearMap.ker A := by
        rw [LinearMap.mem_ker, map_sub]
        exact sub_eq_zero.mpr h
      have h2 : ((z₁ : E) - z₂) ∈ (LinearMap.ker A)ᗮ := (LinearMap.ker A)ᗮ.sub_mem z₁.2 z₂.2
      have h3 := inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal h1 h2)
      exact Subtype.ext (sub_eq_zero.mp h3)
    have hz : A ((LinearMap.ker A)ᗮ.starProjection w) = A w := by
      have hm : w - (LinearMap.ker A)ᗮ.starProjection w ∈ LinearMap.ker A := by
        rw [Submodule.starProjection_orthogonal_val, sub_sub_cancel]
        exact (LinearMap.ker A).starProjection_apply_mem w
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hm
      exact hm.symm
    have hr : (LinearMap.range A).starProjection (A w) = A w :=
      Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self A w)
    let z0 : (LinearMap.ker A)ᗮ :=
      ⟨(LinearMap.ker A)ᗮ.starProjection w, Submodule.starProjection_apply_mem _ w⟩
    have e2 : Function.invFun (fun z : (LinearMap.ker A)ᗮ => A z)
        ((LinearMap.range A).starProjection (A w)) = z0 := by
      rw [hr]
      exact hinj ((Function.invFun_eq (f := fun z : (LinearMap.ker A)ᗮ => A z) ⟨z0, hz⟩).trans
        hz.symm)
    exact congrArg Subtype.val e2
  have hb : b - A x = A (-(x - solution)) := by
    rw [← hsol, map_neg, map_sub, neg_sub]
  have h1 := Submodule.norm_sq_eq_add_norm_sq_starProjection (x - solution) (LinearMap.ker A)
  rw [hb, key, key, map_neg, Submodule.starProjection_orthogonal_val]
  rw [Submodule.starProjection_orthogonal_val] at h1
  have e : x + -(x - solution - (LinearMap.ker A).starProjection (x - solution)) - solution =
      (LinearMap.ker A).starProjection (x - solution) := by abel
  rw [e]
  linarith
