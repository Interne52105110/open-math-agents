import OMAStatements.S_mo_343710
import Mathlib

/-!
Correct a relative lift by transfer, then halve an even difference.
Use Nakayama on the span of the given classes modulo boundaries.
-/

open OMA.S_mo_343710 in
theorem OMA.solution : type_of% @OMA.S_mo_343710.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro D F E G H J d e a b r s hd he de da eb dr es ha hr w hw
    obtain ⟨u,hu⟩ := hr (smithProj w) (by rw [← dr, hw]; rfl)
    let v : ChainW H J := (f2Zero,u,f2Zero)
    have hv : smithProj v = u := by funext i; simp [v,smithProj,f2Add,f2Zero]
    have eq := es v
    rw [hv,hu] at eq
    let z := addW w (e v)
    let t : ChainB E G := (z.1,z.2.1)
    have ht : smithTransfer t = z := by
      refine Prod.ext rfl (Prod.ext rfl ?_)
      funext i
      have aux : ∀ a b c d : Bool, xor c d = xor a b → xor a c = xor b d := by decide
      exact aux _ _ _ _ (congrFun eq i)
    have hh := da t
    rw [ht, show z = addW w (e v) from rfl, hd,hw,de] at hh
    obtain ⟨c,hc⟩ := ha t (congrArg (fun x => (x.1,x.2.1)) hh.symm)
    refine ⟨addW (smithTransfer c) v, ?_⟩
    rw [he,eb,hc,ht]
    have cancel {X : Type} (x y : X → Bool) : f2Add (f2Add x y) y = x := by
      funext i
      exact (show ∀ a b : Bool, xor (xor a b) b = a by decide) (x i) (y i)
    simp [z,addW,cancel]
  · intro I J K d e r s hd _ de dr es hr z hz
    obtain ⟨u,hu⟩ := hr (mod2Chain z) (by rw [← dr,hz]; rfl)
    let v : K → ℤ := fun i => if u i then 1 else 0
    have hv : mod2Chain v = u := by
      funext i
      unfold mod2Chain v
      cases u i <;> rfl
    have eq := es v
    rw [hv,hu] at eq
    let t := fun i => (z i - e v i) / 2
    have ht (i : J) : z i = e v i + 2*t i := by
      have h := congrFun eq i
      simp only [mod2Chain, decide_eq_decide] at h
      unfold t
      omega
    refine ⟨v,t,?_,ht⟩
    rw [show z = addIntChain (e v) (addIntChain t t) by
      funext i; unfold addIntChain; specialize ht i; omega, hd,de,hd] at hz
    funext i
    have h := congrFun hz i
    simp only [addIntChain, zeroIntChain] at h
    change d t i = 0
    omega
  · intro I B m g c h0 ha hn hb
    let S : AddSubgroup (I → ℤ) := {
      carrier := {x | B x}
      add_mem' := fun {x y} => ha x y
      zero_mem' := h0
      neg_mem' := fun {x} => hn x }
    let T := S.toIntSubmodule
    let f := T.mkQ
    let N := Submodule.span ℤ (Set.range (fun i : Fin m => f (g i)))
    let L := Ideal.span {(2 : ℤ)}
    have mem (i : ℕ) (hi : i < m) : f (g i) ∈ N :=
      Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
    have sc (a : ℤ) (x : I → ℤ) : smulIntChain a x = a • x := by
      funext j
      simp [smulIntChain]
    have sub : N ≤ L • N := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      have aux (n : ℕ) (h : n ≤ m) : f (intLinComb (c i) g n) ∈ N := by
        induction n with
        | zero =>
          change f 0 ∈ N
          rw [map_zero]
          exact N.zero_mem
        | succ n ih =>
          rw [intLinComb,sc]
          change f (intLinComb (c i) g n + c i n • g n) ∈ N
          rw [map_add,map_smul]
          exact N.add_mem (ih (by omega)) (N.smul_mem _ (mem n (by omega)))
      have eq : f (g i - smulIntChain 2 (intLinComb (c i) g m)) = 0 :=
        (Submodule.Quotient.mk_eq_zero T).mpr (hb i i.isLt)
      rw [sc,map_sub,map_smul,sub_eq_zero] at eq
      change f (g i) ∈ L • N
      rw [eq]
      exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) (aux m le_rfl)
    have fg : N.FG := Submodule.fg_def.mpr
      ⟨_,Set.finite_range (fun i : Fin m => f (g i)),rfl⟩
    obtain ⟨r,hr,h⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul L N fg sub
    have hd : (2 : ℤ) ∣ r - 1 := Ideal.mem_span_singleton.mp hr
    refine ⟨r,by omega,?_⟩
    intro i hi
    rw [sc]
    apply (Submodule.Quotient.mk_eq_zero T).mp
    change f (r • g i) = 0
    rw [map_smul]
    exact h _ (mem i hi)
