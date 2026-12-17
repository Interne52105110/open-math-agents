import OMAStatements.S_mo_394454
import Mathlib

/-!
At the minimum height the section is nonzero everywhere by connectivity.
Injectivity of restriction then trivializes the class.
-/

open OMA.S_mo_394454 in
theorem OMA.solution : type_of% @OMA.S_mo_394454.main := by
  intro B I a e data
  apply Classical.axiomOfChoice (β := fun _ : B => Int) (r := fun b d => ∀ i, a b i = d * e b i)
  intro b
  obtain ⟨m,h,E,_,⟨i,hi⟩,conn,S,z,P,H,K,o,l,pow,cl,res,k,F,u,v,sec,lift,comm,eq,inj,
    t,ht,⟨rt,ri⟩,R,ord,val,hv,last⟩ := data b
  obtain ⟨w,hw,hz,hp⟩ := sec (h i) hi
  have nz : ∀ j, w j ≠ z := by
    apply conn i (fun j => w j ≠ z)
    · exact fun he => (lt_irrefl _) ((hz i).mp he)
    · intro j k' edge ne he
      exact ne ((hw j k' edge).trans he)
  obtain ⟨x,hx⟩ := lift (hp nz)
  have xt := ri x t ((inj _ (by rw [comm, hx, eq])).trans rt.symm)
  obtain ⟨y,hy⟩ := last (hx.symm.trans ((congrArg cl xt).trans ht))
  exact ⟨ord y, fun j => (hy j).trans (hv y j)⟩
