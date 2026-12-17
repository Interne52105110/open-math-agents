import OMAStatements.S_mo_441758
import Mathlib

/-!
Repeated commutators preserve each branch kernel by multiplying by a power
of its annihilator. Restrict on the diagonal and glue compatible operators.
-/

open OMA.S_mo_441758 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_441758.main := by
  intro K _ n
  let diag : K[X] →ₗ[K] node K :=
    { toFun := fun x => ⟨(x, x), rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let l : node K →ₗ[K] K[X] :=
    { toFun := left K
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let r : node K →ₗ[K] K[X] :=
    { toFun := right K
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have parts (m : ℕ) (D : node K →ₗ[K] node K) (h : orderLE m D) :
      acts K D (l.comp (D.comp diag)) (r.comp (D.comp diag)) ∧
      orderLE m (l.comp (D.comp diag)) ∧ orderLE m (r.comp (D.comp diag)) := by
    have ker (k : ℕ) (F : node K → node K) (hf : F 0 = 0) (ho : orderLE k F)
        (x a : node K) (e : a * x = 0) : a ^ (k + 1) * F x = 0 := by
      induction k generalizing F with
      | zero => rw [pow_one, ← ho a x, e, hf]
      | succ k ih =>
        have t := ih (fun y => F (a * y) - a * F y) (by simp [hf]) (ho a)
        rw [e, hf, mul_sub, mul_zero, sub_eq_zero] at t
        rw [pow_succ _ (k + 1), mul_assoc]
        exact t.symm
    have ord (k : ℕ) (F : node K → node K) (ho : orderLE k F)
        (p : node K →ₗ[K] K[X]) (pm : ∀ a b, p (a*b) = p a * p b)
        (pd : ∀ x, p (diag x) = x) : orderLE k (fun x => p (F (diag x))) := by
      induction k generalizing F with
      | zero =>
        intro a b
        change p (F (diag a * diag b)) = _
        rw [ho, pm, pd]
      | succ k ih =>
        intro a
        have t := ih (fun y => F (diag a * y) - diag a * F y) (ho (diag a))
        simp only [map_sub, pm, pd] at t
        exact t
    refine ⟨?_, ord m D h l (fun _ _ => rfl) (fun _ => rfl),
      ord m D h r (fun _ _ => rfl) (fun _ => rfl)⟩
    intro x
    let a : node K := ⟨(X, 0), by change (X : K[X]).coeff 0 = (0 : K[X]).coeff 0; simp⟩
    let b : node K := ⟨(0, X), by change (0 : K[X]).coeff 0 = (X : K[X]).coeff 0; simp⟩
    have ha := ker m D (map_zero D) h (x - diag (l x)) a (by
      apply Subtype.ext
      change ((X * (l x - l x), 0 * (r x - l x)) : K[X] × K[X]) = (0, 0)
      simp)
    have hb := ker m D (map_zero D) h (x - diag (r x)) b (by
      apply Subtype.ext
      change ((0 * (l x - r x), X * (r x - r x)) : K[X] × K[X]) = (0, 0)
      simp)
    have ea := congrArg (left K) ha
    have eb := congrArg (right K) hb
    rw [map_sub] at ea eb
    change X ^ (m+1) * (l (D x) - l (D (diag (l x)))) = 0 at ea
    change X ^ (m+1) * (r (D x) - r (D (diag (r x)))) = 0 at eb
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp ea).resolve_left (pow_ne_zero _ X_ne_zero)),
      sub_eq_zero.mp ((mul_eq_zero.mp eb).resolve_left (pow_ne_zero _ X_ne_zero))⟩
  constructor
  · intro D h
    obtain ⟨act, ho⟩ := parts n D h
    refine ⟨_, _, act, ho.1, ho.2, ?_⟩
    intro x y he
    let z : node K := ⟨(x,y), he⟩
    have t : (left K (D z)).coeff 0 = (right K (D z)).coeff 0 := (D z).property
    rw [(act z).1, (act z).2] at t
    exact t
  · intro L R hl hr he
    let D : node K →ₗ[K] node K :=
      { toFun := fun z => ⟨(L (l z), R (r z)), he _ _ z.property⟩
        map_add' := fun x y => Subtype.ext (Prod.ext ((L.comp l).map_add x y)
          ((R.comp r).map_add x y))
        map_smul' := fun c x => Subtype.ext (Prod.ext ((L.comp l).map_smul c x)
          ((R.comp r).map_smul c x)) }
    have combine (k : ℕ) (F : node K → node K) (P Q : K[X] → K[X])
        (hp : orderLE k P) (hq : orderLE k Q)
        (e : ∀ x, left K (F x) = P (l x) ∧ right K (F x) = Q (r x)) : orderLE k F := by
      induction k generalizing F P Q with
      | zero =>
        intro a x
        apply Subtype.ext
        apply Prod.ext
        · change left K (F (a*x)) = l a * left K (F x)
          rw [(e _).1, (e _).1]
          exact hp _ _
        · change right K (F (a*x)) = r a * right K (F x)
          rw [(e _).2, (e _).2]
          exact hq _ _
      | succ k ih =>
        intro a
        apply ih _ _ _ (hp (l a)) (hq (r a))
        intro x
        exact ⟨congrArg₂ (· - ·) (e (a*x)).1 (congrArg (l a * ·) (e x).1),
          congrArg₂ (· - ·) (e (a*x)).2 (congrArg (r a * ·) (e x).2)⟩
    refine ⟨D, ⟨fun _ => ⟨rfl, rfl⟩, combine n D L R hl hr fun _ => ⟨rfl, rfl⟩⟩, ?_⟩
    intro F h
    apply LinearMap.ext
    intro x
    exact Subtype.ext (Prod.ext (h.1 x).1 (h.1 x).2)
