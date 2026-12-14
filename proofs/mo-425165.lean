import OMAStatements.S_mo_425165
import Mathlib

/-!
Use the exponential of a nilpotent operator of index three.
The difference at times one and negative one recovers the operator.
An invariant subspace containing a vector with nonzero last coordinate is the whole space.
-/

open OMA.S_mo_425165 in
theorem OMA.solution : type_of% @OMA.S_mo_425165.main := by
  constructor
  · intro V _ _ B h W w hw he
    by_contra hn
    exact (h w hn).ne' (he w hw)
  let T (t : ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun x => ![x 0 + t*x 1 - t^2/2*x 2,x 1 - t*x 2,x 2]
      map_add' := by
        intro x y
        funext i
        fin_cases i <;> simp <;> ring
      map_smul' := by
        intro a x
        funext i
        fin_cases i <;> simp <;> ring }
  let e : Fin 3 → ℝ := ![1,0,0]
  have en : e ≠ 0 := by intro h; simpa [e] using congrFun h 0
  refine ⟨T,?_,⟨?_,?_⟩,?_,?_⟩
  · intro t x y
    simp [lorentzForm,T]
    ring
  · ext x i
    fin_cases i <;> simp [T]
  · intro s t
    ext x i
    fin_cases i <;> simp [T] <;> ring
  · let L : Submodule ℝ (Fin 3 → ℝ) :=
      { carrier := {x | x 1 = 0 ∧ x 2 = 0}
        zero_mem' := ⟨rfl,rfl⟩
        add_mem' := by rintro x y ⟨a,b⟩ ⟨c,d⟩; simp [a,b,c,d]
        smul_mem' := by rintro a x ⟨b,c⟩; simp [b,c] }
    refine ⟨L,?_,?_,?_,?_⟩
    · exact fun h => en (Submodule.mem_bot ℝ |>.mp (h ▸ (show e ∈ L from ⟨rfl,rfl⟩)))
    · intro h
      have m : (fun _ => (1 : ℝ)) ∈ L := by rw [h]; trivial
      exact one_ne_zero m.1
    · rintro t x ⟨a,b⟩
      exact ⟨by change x 1 - t*x 2 = 0; simp [a,b],b⟩
    · rintro x ⟨a,b⟩
      simp [lorentzForm,a,b]
  · intro W inv nd hn
    let N (x : Fin 3 → ℝ) : Fin 3 → ℝ := ![x 1,-x 2,0]
    have step (x) (hx : x ∈ W) : N x ∈ W := by
      have eq : N x = (1/2 : ℝ) • (T 1 x - T (-1) x) := by
        funext i
        fin_cases i <;> simp [N,T] <;> ring
      rw [eq]
      exact W.smul_mem _ (W.sub_mem (inv _ x hx) (inv _ x hx))
    have scale (a : ℝ) (ha : a ≠ 0) (h : a • e ∈ W) : e ∈ W := by
      simpa [smul_smul,ha] using W.smul_mem a⁻¹ h
    by_cases h : ∃ x ∈ W, x 2 ≠ 0
    · obtain ⟨x,hx,h2⟩ := h
      have he : e ∈ W := by
        apply scale (-x 2) (neg_ne_zero.mpr h2)
        have eq : -x 2 • e = N (N x) := by
          funext i
          fin_cases i <;> simp [N,e]
        rw [eq]
        exact step _ (step _ hx)
      apply top_unique
      intro y _
      let a := y 2 / x 2
      let b := (a*x 1 - y 1) / x 2
      have eq : y = a • x + b • N x + (y 0 - a*x 0 - b*x 1) • e := by
        funext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        fin_cases i <;> simp [e,N,a,b] <;> field_simp
        ring
      rw [eq]
      exact W.add_mem (W.add_mem (W.smul_mem _ hx) (W.smul_mem _ (step _ hx))) (W.smul_mem _ he)
    · push Not at h
      have ne : e ∉ W := fun he => en (nd e he (by
        intro u hu
        simp [lorentzForm,e,h u hu]))
      apply False.elim
      apply hn
      apply bot_unique
      intro x hx
      have h2 := h x hx
      have h1 : x 1 = 0 := by
        by_contra ha
        apply ne
        apply scale (x 1) ha
        have eq : x 1 • e = N x := by
          funext i
          fin_cases i <;> simp [N,e,h2]
        rw [eq]
        exact step x hx
      apply (Submodule.mem_bot ℝ).mpr
      exact nd x hx (by intro u hu; simp [lorentzForm,h1,h2,h u hu])
