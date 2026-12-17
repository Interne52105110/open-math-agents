import OMAStatements.S_mo_315993
import Mathlib

/-!
Invariance makes the eigenvector isotropic. Pair it with a nonorthogonal
vector and adjust the square to minus one. The adjoint identity would then
give a negative squared norm. Matrix units test the trace pairing.
-/

open OMA.S_mo_315993  in
theorem OMA.solution : type_of% @OMA.S_mo_315993.main := by
  have obs (W : Type) [AddCommGroup W] [Module ℝ W] (B : Form W)
      (br : W → W → W) (hm : metric br B)
      (he : ∃ h e, e ≠ 0 ∧ br h e = e) : obstructed B := by
    obtain ⟨h,e,hn,hh⟩ := he
    have hz := hm.2.2 h e e
    rw [hh] at hz
    have hee : B e e = 0 := by linarith
    obtain ⟨y,hy⟩ := not_forall.mp (mt (hm.2.1 e) hn)
    let t := (-1 - B y y) / (2 * B e y)
    let x := y + t • e
    have hx : B x x = -1 := by
      simp only [x, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
        smul_eq_mul, hee, hm.1 y e]
      have ht : t * (2 * B e y) = -1 - B y y := div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hy)
      linarith
    have hs : square B (0,x,0,0) = -1 := by simp [square, hx]
    refine ⟨(0,x,0,0), rfl, ?_, hs, ?_⟩
    · intro heq
      have h0 : x = 0 := congrArg Prod.fst heq
      simp [h0] at hx
    · intro H _ _ v a c hv ha adj bad
      rw [ha, map_zero, sub_zero, hs] at bad
      have hinner := adj v (c v)
      rw [bad, inner_smul_right, inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K, hv] at hinner
      have hr := congrArg Complex.re hinner
      norm_num [pow_two, Complex.mul_re] at hr
      nlinarith [sq_nonneg ‖c v‖]
  refine ⟨?_, ?_, ?_⟩
  · intro W _ _ B
    refine ⟨?_, ?_, ?_, ?_, obs W B, ?_⟩
    · rintro ⟨a,b,c,d⟩ ⟨u,v,w,z⟩ ha hu
      change a = d at ha
      change u = z at hu
      subst d
      subst z
      simp only [transv, shift, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl,rfl⟩
        exact ⟨u-a, by simp⟩
      · rintro ⟨_,_,h1,h2,_⟩
        exact ⟨h1,h2⟩
    · rintro ⟨x,y⟩
      exact ⟨(0,x,y,0),rfl,rfl⟩
    · rintro ⟨a,b,c,d⟩ ha s
      change a = d at ha
      subst d
      exact ⟨rfl, by simp [square, shift]⟩
    · constructor
      · intro hp x
        simpa [square] using hp (0,x,0,0) rfl
      · rintro hp ⟨a,b,c,d⟩ ha
        change a = d at ha
        subst d
        simpa [square] using add_nonneg (hp b) (hp c)
    · intro f g sep
      have van (p : Event) (z : Space) (r : ℝ) (hr : |r| = ‖z‖) :
          B (f p) (g (p.1+r,p.2+z)) = 0 := by
        by_cases hf : f p = 0
        · simp [hf]
        by_cases hg : g (p.1+r,p.2+z) = 0
        · simp [hg]
        have ht := sep p _ hf hg
        simp [hr] at ht
      unfold causal
      have hp (p : Event) (z : Space) :
          B (f p) (g (p.1 + ‖z‖,p.2+z)) = 0 := van p z _ (abs_of_nonneg (norm_nonneg _))
      have hn (p : Event) (z : Space) :
          B (f p) (g (p.1 - ‖z‖,p.2+z)) = 0 := by
        rw [sub_eq_add_neg]
        exact van p z _ (by simp)
      simp [hp, hn]
  · let B : Form Mat := LinearMap.mk₂ ℝ (fun x y : Mat => (x*y).trace)
      (by intros; simp [add_mul]) (by intros; simp)
      (by intros; simp [mul_add]) (by intros; simp)
    refine ⟨B, ⟨?_, ?_, ?_⟩, fun _ _ => rfl⟩
    · exact fun x y => Matrix.trace_mul_comm x y
    · intro x hx
      ext i j
      have h := hx (Matrix.single j i 1)
      change (x * Matrix.single j i 1).trace = 0 at h
      fin_cases i <;> fin_cases j <;> simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply] using h
    · intro h x y
      change ((h*x-x*h)*y).trace + (x*(h*y-y*h)).trace = 0
      rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub, mul_assoc, mul_assoc,
        Matrix.trace_mul_comm h (x*y), mul_assoc]
      ring
  · intro B hm
    apply obs Mat B comm hm
    refine ⟨!![1,0;0,0], !![0,1;0,0], ?_, ?_⟩
    · intro hz
      have := congrArg (fun m : Mat => m 0 1) hz
      norm_num at this
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [OMA.S_mo_315993.comm, Matrix.mul_apply, Fin.sum_univ_two]
