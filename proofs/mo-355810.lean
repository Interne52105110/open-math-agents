import OMAStatements.S_mo_355810
import Mathlib

/-!
The partial derivatives form a unimodular pair modulo the equation. The determinant against that pair is surjective and its kernel is exactly the generated line.
-/

theorem OMA.solution : type_of% @OMA.S_mo_355810.main := by
  have aux (B : Type) [CommRing B] (x y a b : B) (h : a*x+b*y=1) :
      Nonempty (((B × B) ⧸ Submodule.span B ({(x,y)} : Set (B × B))) ≃ₗ[B] B) := by
    let d : (B × B) →ₗ[B] B :=
      { toFun := fun z => x*z.2 - y*z.1
        map_add' := by intro u v; simp only [Prod.fst_add, Prod.snd_add]; ring
        map_smul' := by
          intro c u
          change x*(c*u.2) - y*(c*u.1) = c*(x*u.2-y*u.1)
          ring }
    have hd : Function.Surjective d := by
      intro t
      refine ⟨(-b*t,a*t), ?_⟩
      change x*(a*t)-y*(-b*t)=t
      linear_combination t*h
    have hk : Submodule.span B ({(x,y)} : Set (B × B)) = LinearMap.ker d := by
      apply le_antisymm
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        change x*y-y*x=0
        ring
      rintro ⟨u,v⟩ he
      change x*v-y*u=0 at he
      refine Submodule.mem_span_singleton.mpr ⟨a*u+b*v, ?_⟩
      apply Prod.ext
      · change (a*u+b*v)*x=u
        linear_combination u*h + b*he
      change (a*u+b*v)*y=v
      linear_combination v*h - a*he
    exact ⟨(Submodule.quotEquivOfEq _ _ hk).trans (d.quotKerEquivOfSurjective hd)⟩
  intro k _ q f A ι I R π h
  have hm : (1 : A) ∈ Ideal.span ({ι f, ι (MvPolynomial.pderiv 0 f),
      ι (MvPolynomial.pderiv 1 f)} : Set A) := by rw [h]; exact Submodule.mem_top
  obtain ⟨c,z,hc,hab⟩ := Ideal.mem_span_insert.mp hm
  obtain ⟨a,b,rfl⟩ := Ideal.mem_span_pair.mp hc
  have hz : Ideal.Quotient.mk I (ι f) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  apply aux R _ _ (Ideal.Quotient.mk I a) (Ideal.Quotient.mk I b)
  have he := congrArg (Ideal.Quotient.mk I) hab
  rw [map_one, map_add, map_mul, hz, mul_zero, zero_add, map_add, map_mul, map_mul] at he
  exact he.symm
