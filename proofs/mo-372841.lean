import OMAStatements.S_mo_372841
import Mathlib

/-!
Use the same rank one corner twice. The identity and a sign conjugation agree
on this corner. Compressing the first copy by the unit of the second puts
it in the second copy, so both cocones would have to agree everywhere.
-/

set_option maxHeartbeats 1000000 in
open scoped MultiplierAlgebra Matrix.Norms.L2Operator in
open OMA.S_mo_372841 DoubleCentralizer in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372841.main) := by
  intro H
  have cent {A : Type} [NonUnitalCStarAlgebra A] (m : 𝓜(ℂ, A)) (a b : A) :
      m.snd a * b = a * m.fst b := by
    cases m
    solve_by_elim
  have cancelL {A : Type} [NonUnitalCStarAlgebra A] (a b : A)
      (h : ∀ c : A, c * a = c * b) : a = b := by
    have hz : star (a - b) * (a - b) = 0 := by rw [mul_sub, h, sub_self]
    have hn : ‖star (a - b) * (a - b)‖ = ‖a - b‖ * ‖a - b‖ := CStarRing.norm_star_mul_self
    rw [hz, norm_zero, eq_comm, mul_self_eq_zero, norm_eq_zero, sub_eq_zero] at hn
    exact hn
  have ideal {A : Type} [NonUnitalCStarAlgebra A] (m : 𝓜(ℂ, A)) (a : A) :
      m * embed A a = embed A (m.fst a) := by
    ext b
    · change m.fst (a * b) = m.fst a * b
      apply cancelL
      intro c
      rw [← cent, ← mul_assoc, cent, mul_assoc]
    · change m.snd b * a = b * m.fst a
      exact cent m b a
  have ideal' {A : Type} [NonUnitalCStarAlgebra A] (a : A) (m : 𝓜(ℂ, A)) :
      embed A a * m = embed A (m.snd a) := by
    ext b
    · change a * m.fst b = m.snd a * b
      exact (cent m a b).symm
    · change m.snd (b * a) = b * m.snd a
      apply star_injective
      apply cancelL
      intro c
      apply star_injective
      rw [star_mul, star_mul, star_star, star_star, cent, mul_assoc, ← cent, mul_assoc]
  have unit {A : Type} [CStarAlgebra A] : embed A 1 = 1 := by
    ext x <;> simp [embed]
  have liftM {A B : Type} [CStarAlgebra A] [CStarAlgebra B]
      (k : A →⋆ₙₐ[ℂ] B) (hk : Continuous k) :
      ∃ f : GeneralizedHom A B, ∀ a, f.hom (embed A a) = embed B (k a) := by
    have sur (m : 𝓜(ℂ, A)) : ∃ a, embed A a = m :=
      ⟨m.fst 1, by rw [← ideal, unit, mul_one]⟩
    have ev (a : A) : (embed A a).fst 1 = a := by
      change a * 1 = a
      exact mul_one a
    let l : 𝓜(ℂ, A) →⋆ₙₐ[ℂ] A :=
      { toFun := fun m => m.fst 1
        map_zero' := by rw [← map_zero (embed A)]; exact ev 0
        map_add' := by
          intro x y
          obtain ⟨a, rfl⟩ := sur x
          obtain ⟨b, rfl⟩ := sur y
          rw [← map_add, ev, ev, ev]
        map_mul' := by
          intro x y
          obtain ⟨a, rfl⟩ := sur x
          obtain ⟨b, rfl⟩ := sur y
          rw [← map_mul, ev, ev, ev]
        map_smul' := by
          intro c x
          obtain ⟨a, rfl⟩ := sur x
          simp [← map_smul, ev]
        map_star' := by
          intro x
          obtain ⟨a, rfl⟩ := sur x
          rw [← map_star, ev, ev] }
    refine ⟨⟨(embed B).comp (k.comp l), ?_⟩, fun a => congrArg (fun x => embed B (k x)) (ev a)⟩
    let _ := strictTopology A
    have pair : Continuous (fun m : 𝓜(ℂ, A) =>
        ((fun a : A => m.fst a), (fun a : A => m.snd a))) := continuous_induced_dom
    have hc : Continuous (fun m : 𝓜(ℂ, A) => k (m.fst 1)) :=
      hk.comp ((continuous_apply (1 : A)).comp pair.fst)
    apply continuous_induced_rng.mpr
    exact (continuous_pi fun b => hc.mul continuous_const).prodMk
      (continuous_pi fun b => continuous_const.mul hc)
  let p : (Matrix (Fin 2) (Fin 2) ℂ) := !![1, 0; 0, 0]
  let t : (Matrix (Fin 2) (Fin 2) ℂ) := !![0, 1; 1, 0]
  let s : (Matrix (Fin 2) (Fin 2) ℂ) := !![1, 0; 0, -1]
  have pp : p * p = p := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [p, Matrix.mul_apply, Fin.sum_univ_two]
  have ps : star p = p := by
    ext i j
    change star (p j i) = p i j
    fin_cases i <;> fin_cases j <;> simp [p]
  let corner : ℂ →⋆ₙₐ[ℂ] (Matrix (Fin 2) (Fin 2) ℂ) :=
    { toFun := fun z => z • p
      map_zero' := zero_smul _ _
      map_add' := fun a b => add_smul a b p
      map_mul' := by intro a b; rw [smul_mul_assoc, mul_smul_comm, pp, mul_smul]
      map_smul' := by intro a b; exact mul_smul a b p
      map_star' := by intro a; rw [star_smul, ps] }
  obtain ⟨j, hj⟩ := liftM corner (continuous_id.smul continuous_const)
  have full : IsFullCorner j := by
    constructor
    · intro a b h
      change j.hom (embed ℂ a) = j.hom (embed ℂ b) at h
      rw [hj, hj] at h
      have hh := congrArg (fun m : 𝓜(ℂ, (Matrix (Fin 2) (Fin 2) ℂ)) => m.fst 1 0 0) h
      change (a • p * 1 : (Matrix (Fin 2) (Fin 2) ℂ)) 0 0 = (b • p * 1 : (Matrix (Fin 2) (Fin 2) ℂ)) 0 0 at hh
      simpa [p] using hh
    refine ⟨embed (Matrix (Fin 2) (Fin 2) ℂ) p, by rw [← map_star, ps], by rw [← map_mul, pp], ?_, ?_⟩
    · change _ = Set.range (fun b : (Matrix (Fin 2) (Fin 2) ℂ) => embed (Matrix (Fin 2) (Fin 2) ℂ) (p * (b * p)))
      ext x
      constructor
      · rintro ⟨z, rfl⟩
        refine ⟨z • p, ?_⟩
        dsimp only
        rw [hj]
        change embed (Matrix (Fin 2) (Fin 2) ℂ) (p * (z • p * p)) =
          embed (Matrix (Fin 2) (Fin 2) ℂ) (z • p)
        rw [smul_mul_assoc, pp, mul_smul_comm, pp]
      · rintro ⟨b, rfl⟩
        refine ⟨b 0 0, ?_⟩
        dsimp only
        rw [hj]
        apply congrArg (embed (Matrix (Fin 2) (Fin 2) ℂ))
        change b 0 0 • p = _
        ext i k
        fin_cases i <;> fin_cases k <;> simp [p, Matrix.mul_apply, Fin.sum_univ_two]
    · have ht : p + t * (p * t) = 1 := by
        ext i k
        fin_cases i <;> fin_cases k <;> simp [p, t]
      intro x
      apply subset_closure
      change x ∈ Submodule.span ℂ (Set.range fun xy : (Matrix (Fin 2) (Fin 2) ℂ) × (Matrix (Fin 2) (Fin 2) ℂ) => xy.1 * (p * xy.2))
      have he : x = x * (p * 1) + x * t * (p * t) := by
        rw [mul_one, mul_assoc x t, ← mul_add, ht, mul_one]
      rw [he]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨(x, 1), rfl⟩)
        (Submodule.subset_span ⟨(x * t, t), rfl⟩)
  obtain ⟨D, inst, g, i, push, hi⟩ := H ℂ (Matrix (Fin 2) (Fin 2) ℂ) (Matrix (Fin 2) (Fin 2) ℂ) j j full
  have ss : s * s = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [s, Matrix.mul_apply, Fin.sum_univ_two]
  have st : star s = s := by
    ext a b
    change star (s b a) = s a b
    fin_cases a <;> fin_cases b <;> simp [s]
  let conjM : (Matrix (Fin 2) (Fin 2) ℂ) →⋆ₙₐ[ℂ] (Matrix (Fin 2) (Fin 2) ℂ) :=
    { toFun := fun x => s * x * s
      map_zero' := by simp
      map_add' := by intros; simp [mul_add, add_mul]
      map_mul' := by intros; simp only [mul_assoc]; rw [← mul_assoc s s, ss, one_mul]
      map_smul' := by intros; simp
      map_star' := by intros; simp [star_mul, st, mul_assoc] }
  obtain ⟨u, hu⟩ := liftM conjM ((continuous_const.mul continuous_id).mul continuous_const)
  let v : GeneralizedHom (Matrix (Fin 2) (Fin 2) ℂ) (Matrix (Fin 2) (Fin 2) ℂ) :=
    ⟨NonUnitalStarAlgHom.id ℂ _, @continuous_id _ (strictTopology (Matrix (Fin 2) (Fin 2) ℂ))⟩
  have agree : u.hom.comp j.hom = v.hom.comp j.hom := by
    apply DFunLike.ext
    intro m
    have hm := ideal m 1
    rw [unit, mul_one] at hm
    rw [hm]
    change u.hom (j.hom (embed ℂ (m.fst 1))) = j.hom (embed ℂ (m.fst 1))
    rw [hj, hu]
    apply congrArg (embed (Matrix (Fin 2) (Fin 2) ℂ))
    change s * (m.fst 1 • p) * s = m.fst 1 • p
    rw [mul_smul_comm, smul_mul_assoc]
    have sp : s * p * s = p := by
      ext a b
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases a <;> fin_cases b <;> simp [s, p]
    rw [sp]
  obtain ⟨w, ⟨wg, wi⟩, _⟩ := push.2 (Matrix (Fin 2) (Fin 2) ℂ) u v agree
  obtain ⟨r, ⟨rg, ri⟩, _⟩ := push.2 (Matrix (Fin 2) (Fin 2) ℂ) v v rfl
  obtain ⟨q, _, qq, ran, _⟩ := hi.2
  have hr : Set.range (fun a => i.hom (embed (Matrix (Fin 2) (Fin 2) ℂ) a)) =
      Set.range (fun d : D => q * (embed D d * q)) := by
    simp only [ideal', ideal]
    exact ran
  let e := i.hom (embed (Matrix (Fin 2) (Fin 2) ℂ) 1)
  obtain ⟨d, hd⟩ := (show e ∈ Set.range (fun d : D => q * (embed D d * q)) from
    hr ▸ (show e ∈ Set.range (fun a => i.hom (embed (Matrix (Fin 2) (Fin 2) ℂ) a)) from ⟨1, rfl⟩))
  change q * (embed D d * q) = e at hd
  have qe : q * e = e := by rw [← hd, ← mul_assoc, qq]
  have eq : e * q = e := by rw [← hd, mul_assoc, mul_assoc, qq]
  let x := g.hom (embed (Matrix (Fin 2) (Fin 2) ℂ) t)
  have mem : e * x * e ∈ Set.range (fun a => i.hom (embed (Matrix (Fin 2) (Fin 2) ℂ) a)) := by
    rw [hr]
    have he := hd
    rw [ideal', ideal] at he
    obtain ⟨b, hb⟩ : ∃ b, embed D b = e * x * e :=
      by
        rw [← he, ideal', ideal]
        exact ⟨_, rfl⟩
    refine ⟨b, ?_⟩
    change q * (embed D b * q) = e * x * e
    rw [hb, mul_assoc (e * x) e q, eq, ← mul_assoc q, ← mul_assoc q, qe]
  obtain ⟨a, ha⟩ := mem
  change i.hom (embed (Matrix (Fin 2) (Fin 2) ℂ) a) = e * x * e at ha
  have eval (f h : GeneralizedHom (Matrix (Fin 2) (Fin 2) ℂ) (Matrix (Fin 2) (Fin 2) ℂ)) (l : GeneralizedHom D (Matrix (Fin 2) (Fin 2) ℂ))
      (lg : l.hom.comp g.hom = f.hom) (li : l.hom.comp i.hom = h.hom) :
      h.hom (embed (Matrix (Fin 2) (Fin 2) ℂ) a) = h.hom (embed (Matrix (Fin 2) (Fin 2) ℂ) 1) * f.hom (embed (Matrix (Fin 2) (Fin 2) ℂ) t) * h.hom (embed (Matrix (Fin 2) (Fin 2) ℂ) 1) := by
    rw [← lg, ← li]
    have hh := congrArg l.hom ha
    rw [map_mul, map_mul] at hh
    exact hh
  have h₁ := eval u v w wg wi
  have h₂ := eval v v r rg ri
  rw [hu] at h₁
  have h : embed (Matrix (Fin 2) (Fin 2) ℂ) 1 * embed (Matrix (Fin 2) (Fin 2) ℂ) (conjM t) * embed (Matrix (Fin 2) (Fin 2) ℂ) 1 = embed (Matrix (Fin 2) (Fin 2) ℂ) 1 * embed (Matrix (Fin 2) (Fin 2) ℂ) t * embed (Matrix (Fin 2) (Fin 2) ℂ) 1 :=
    h₁.symm.trans h₂
  rw [unit, one_mul, mul_one, one_mul, mul_one] at h
  have hn := congrArg (fun m : 𝓜(ℂ, (Matrix (Fin 2) (Fin 2) ℂ)) => m.fst 1 0 1) h
  change (s * t * s * 1 : (Matrix (Fin 2) (Fin 2) ℂ)) 0 1 = (t * 1 : (Matrix (Fin 2) (Fin 2) ℂ)) 0 1 at hn
  rw [mul_one, mul_one] at hn
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at hn
  norm_num [s, t] at hn
