import OMAStatements.S_mo_282082
import Mathlib

/-!
Use a diagonal sign and a coordinate swap. They anticommute and generate
both coordinate axes from every nonzero invariant subspace.
-/

open OMA.S_mo_282082 in
theorem OMA.solution : type_of% @OMA.S_mo_282082.main := by
  let R : Bool × Bool → Mat := fun p =>
    !![if p.2 then 0 else 1, if p.2 then 1 else 0;
       if p.2 then (if p.1 then -1 else 1) else 0,
       if p.2 then 0 else (if p.1 then -1 else 1)]
  let F : LorentzPlane → Mat := fun g => R g.2
  have he : R (false,false) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨F, (continuous_of_discreteTopology (f := R)).comp continuous_snd,
    ?_,he,?_,fun _ => he,?_,?_⟩
  · rintro ⟨_,a,b⟩
    cases a <;> cases b <;> norm_num [F,R,Matrix.det_fin_two]
  · rintro ⟨_,a,b⟩ ⟨_,c,d⟩
    refine ⟨if b && c then -1 else 1, ?_⟩
    ext i j
    cases a <;> cases b <;> cases c <;> cases d <;> fin_cases i <;> fin_cases j <;>
      norm_num [F,R,lorentzMul,Matrix.mul_apply,Fin.sum_univ_two]
  · intro W hw
    have swap (x y : ℂ) (h : ![x,y] ∈ W) : ![y,x] ∈ W := by
      convert hw (0,false,true) _ h using 1
      ext i
      fin_cases i <;> simp [F,R,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    have full (x : ℂ) (hx : x ≠ 0) (h : ![x,0] ∈ W) : W = ⊤ := by
      apply top_unique
      intro v _
      have e : v = (v 0 / x) • ![x,0] + (v 1 / x) • ![0,x] := by
        ext i
        fin_cases i <;> simp [hx]
      rw [e]
      exact W.add_mem (W.smul_mem _ h) (W.smul_mem _ (swap _ _ h))
    have step (x y : ℂ) (hx : x ≠ 0) (h : ![x,y] ∈ W) : W = ⊤ := by
      apply full (2*x) (mul_ne_zero two_ne_zero hx)
      convert W.add_mem h (hw (0,true,false) _ h) using 1
      ext i
      fin_cases i <;> simp [F,R,two_mul]
    by_cases h : W = ⊥
    · exact Or.inl h
    right
    obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    have e : ![v 0,v 1] = v := by ext i; fin_cases i <;> rfl
    have hv' : ![v 0,v 1] ∈ W := by rw [e]; exact hv
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := by
        intro h1
        apply hn
        ext i
        fin_cases i <;> simp [h0,h1]
      exact step _ _ h1 (swap _ _ hv')
    exact step _ _ h0 hv'
  · rintro ⟨c,h⟩
    let a : LorentzPlane := (0,true,false)
    let b : LorentzPlane := (0,false,true)
    have e : lorentzMul a b = lorentzMul b a := by simp [a,b,lorentzMul]
    have h1 := h a b
    rw [e, ← h b a] at h1
    have h2 := congrArg (fun m : Mat => m 0 1) h1
    have ha := (c a).ne_zero
    have hb := (c b).ne_zero
    have h3 : (c a : ℂ) * (c b : ℂ) = -((c b : ℂ) * (c a : ℂ)) := by
      simpa [F,R,Matrix.mul_apply,Fin.sum_univ_two,show a.2 = (true,false) from rfl,
        show b.2 = (false,true) from rfl] using h2
    exact (mul_ne_zero ha hb) (by linear_combination h3 / 2)
