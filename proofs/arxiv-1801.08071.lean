import OMAStatements.S_arxiv_1801_08071
import Mathlib

/-!
The map f ↦ f ∘ dV - (-1)^p • dW ∘ f is linear on all of Hom(V, W) and sends degree p maps
to degree p - 1 maps, so it restricts to the graded pieces. Applying it twice, the terms
f ∘ dV ∘ dV and dW ∘ dW ∘ f vanish and the two cross terms cancel since (-1)^(p-1) = -(-1)^p.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_08071.main := by
  intro R V W _ _ _ _ _ A B _ _ _ _ dV dW hV hW
  have mem : ∀ (p : ℤ) (f : OMA.S_arxiv_1801_08071.degreeHom A B p),
      (f : V →ₗ[R] W).comp (dV : V →ₗ[R] V) -
          (p.negOnePow : ℤ) • (dW : W →ₗ[R] W).comp (f : V →ₗ[R] W)
        ∈ OMA.S_arxiv_1801_08071.degreeHom A B (p - 1) := by
    intro p f i x hx
    have h1 : (f : V →ₗ[R] W) ((dV : V →ₗ[R] V) x) ∈ B (i + -1 + p) := f.2 _ _ (dV.2 i x hx)
    have h2 : (dW : W →ₗ[R] W) ((f : V →ₗ[R] W) x) ∈ B (i + p + -1) := dW.2 _ _ (f.2 i x hx)
    rw [show i + -1 + p = i + (p - 1) by ring] at h1
    rw [show i + p + -1 = i + (p - 1) by ring] at h2
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply]
    exact Submodule.sub_mem _ h1 (zsmul_mem h2 _)
  refine ⟨fun p => LinearMap.codRestrict (OMA.S_arxiv_1801_08071.degreeHom A B (p - 1))
      (({ toFun := fun g : V →ₗ[R] W =>
            g.comp (dV : V →ₗ[R] V) - (p.negOnePow : ℤ) • (dW : W →ₗ[R] W).comp g
          map_add' := fun g h => by
            ext x
            simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
              LinearMap.comp_apply, map_add, smul_add]
            abel
          map_smul' := fun c g => by
            ext x
            simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_smul,
              RingHom.id_apply, smul_sub]
            rw [smul_comm] } : (V →ₗ[R] W) →ₗ[R] (V →ₗ[R] W)) ∘ₗ
        (OMA.S_arxiv_1801_08071.degreeHom A B p).subtype) (fun f => mem p f),
    fun p f => rfl, ?_⟩
  intro p
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  have hvx : (dV : V →ₗ[R] V) ((dV : V →ₗ[R] V) x) = 0 := LinearMap.congr_fun hV x
  have hwx : ∀ w, (dW : W →ₗ[R] W) ((dW : W →ₗ[R] W) w) = 0 := fun w => LinearMap.congr_fun hW w
  have hε : (((p - 1).negOnePow : ℤˣ) : ℤ) = -((p.negOnePow : ℤˣ) : ℤ) := by
    rw [Int.negOnePow_sub, Int.negOnePow_one, mul_neg, mul_one, Units.val_neg]
  show (((f : V →ₗ[R] W).comp (dV : V →ₗ[R] V) -
      (p.negOnePow : ℤ) • (dW : W →ₗ[R] W).comp (f : V →ₗ[R] W)).comp (dV : V →ₗ[R] V) -
      ((p - 1).negOnePow : ℤ) • (dW : W →ₗ[R] W).comp ((f : V →ₗ[R] W).comp (dV : V →ₗ[R] V) -
      (p.negOnePow : ℤ) • (dW : W →ₗ[R] W).comp (f : V →ₗ[R] W))) x = 0
  rw [hε]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.comp_apply,
    map_sub, map_zsmul, hvx, hwx, map_zero, neg_smul, smul_zero, sub_zero]
  abel
