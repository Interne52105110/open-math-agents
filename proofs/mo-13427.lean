import OMAStatements.S_mo_13427
import Mathlib

/-!
Left concatenation acts on functions by shifting the first argument.
On generators this is also a shift of the second argument of the left factor.
That description extends by linearity and determines the product uniquely.
-/

open OMA.S_mo_13427 in
theorem OMA.solution : type_of% @OMA.S_mo_13427.main := by
  intro A L
  let W := FreeMonoid A
  let V := contextSpace L
  let c := contextVecMem L
  have ind (P : V → Prop) (gen : ∀ x, P (c x)) (zero : P 0)
      (add : ∀ u v, P u → P v → P (u + v))
      (sm : ∀ (a : ℝ) u, P u → P (a • u)) (u : V) : P u := by
    rcases u with ⟨u,hu⟩
    change u ∈ Submodule.span ℝ (Set.range (contextVec L)) at hu
    induction hu using Submodule.span_induction with
    | mem y hy => obtain ⟨x,rfl⟩ := hy; exact gen x
    | zero => exact zero
    | add _ _ _ _ h k => exact add _ _ h k
    | smul a _ _ h => exact sm a _ h
  have ext (f g : V →ₗ[ℝ] V) (h : ∀ x, f (c x) = g (c x)) : f = g := by
    apply LinearMap.ext
    refine ind (fun x => f x = g x) h ?_ ?_ ?_
    · simp
    · intro u v hu hv
      rw [map_add,map_add,hu,hv]
    · intro a u hu
      rw [map_smul,map_smul,hu]
  have ex (u : V) : ∃ f : V →ₗ[ℝ] V, ∀ (y p q : W),
      (f (c y)).val (p,q) = u.val (p,y*q) := by
    induction u using ind with
    | zero => exact ⟨0,fun _ _ _ => rfl⟩
    | add u v hu hv =>
      obtain ⟨f,hf⟩ := hu
      obtain ⟨g,hg⟩ := hv
      exact ⟨f+g, fun y p q => congrArg₂ (· + ·) (hf y p q) (hg y p q)⟩
    | sm a u hu =>
      obtain ⟨f,hf⟩ := hu
      exact ⟨a • f, fun y p q => congrArg (a * ·) (hf y p q)⟩
    | gen x =>
      let T := fun (v : V) (p : W × W) => v.val (p.1*x,p.2)
      have mem (v : V) : T v ∈ contextSpace L := by
        induction v using ind with
        | gen y =>
          have e : T (c y) = contextVec L (x*y) := by
            funext p
            change L (p.1*x*y*p.2) = L (p.1*(x*y)*p.2)
            rw [mul_assoc p.1 x y]
          rw [e]
          exact (c (x*y)).property
        | zero => exact (contextSpace L).zero_mem
        | add _ _ h k => exact (contextSpace L).add_mem h k
        | sm a _ h => exact (contextSpace L).smul_mem a h
      refine ⟨{ toFun := fun v => ⟨T v,mem v⟩
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl }, ?_⟩
      intro y p q
      change L (p*x*y*q) = L (p*x*(y*q))
      rw [mul_assoc]
  choose f hf using ex
  let M : V →ₗ[ℝ] V →ₗ[ℝ] V :=
    { toFun := f
      map_add' := by
        intro u v
        apply ext
        intro y
        apply Subtype.ext
        funext ⟨p,q⟩
        exact (hf (u+v) y p q).trans (congrArg₂ (· + ·) (hf u y p q) (hf v y p q)).symm
      map_smul' := by
        intro a u
        apply ext
        intro y
        apply Subtype.ext
        funext ⟨p,q⟩
        exact (hf (a • u) y p q).trans (congrArg (a * ·) (hf u y p q)).symm }
  have prod (x y : W) : M (c x) (c y) = c (x*y) := by
    apply Subtype.ext
    funext ⟨p,q⟩
    refine (hf (c x) y p q).trans ?_
    change L (p*x*(y*q)) = L (p*(x*y)*q)
    simp only [mul_assoc]
  refine ⟨M, ⟨prod, ?_, ?_, ?_⟩, ?_⟩
  · intro u v w
    induction u using ind with
    | zero => simp
    | add a b ha hb => simp [ha,hb]
    | sm a b hb => simp [hb]
    | gen x =>
      induction v using ind with
      | zero => simp
      | add a b ha hb => simp [ha,hb]
      | sm a b hb => simp [hb]
      | gen y =>
        induction w using ind with
        | zero => simp
        | add a b ha hb => simp [ha,hb]
        | sm a b hb => simp [hb]
        | gen z => simp only [prod,mul_assoc]
  · exact LinearMap.congr_fun (ext (M (c 1)) LinearMap.id (by intro x; rw [prod,one_mul]; rfl))
  · exact LinearMap.congr_fun (ext (M.flip (c 1)) LinearMap.id (by
      intro x
      change M (c x) (c 1) = c x
      rw [prod,mul_one]))
  · intro N h
    apply LinearMap.ext
    intro u
    apply ext
    intro y
    exact LinearMap.congr_fun (ext (N.flip (c y)) (M.flip (c y))
      (fun x => (h.1 x y).trans (prod x y).symm)) u
