import OMAStatements.S_mo_87155
import Mathlib

/-!
An eventual mask kills the axis kernel near the origin. Factoring out powers
of X classifies primes below it. Coordinate evaluations force supported
sections to vanish globally, whereas the local closed part is a singleton.
-/

open OMA.S_mo_87155 Polynomial Filter in
theorem OMA.solution : type_of% @OMA.S_mo_87155.main := by
  let extP (f : ℚ[X]) : R := ⟨(f,fun _ => f.eval 0),Eventually.of_forall fun _ => rfl⟩
  let t : PrimeSpectrum R := ⟨RingHom.ker axis,RingHom.ker_isPrime _⟩
  have vy : v ∈ y.asIdeal := (show (X:ℚ[X]).eval 0 = 0 by simp)
  have vt : v ∉ t.asIdeal := (show (X:ℚ[X]) ≠ 0 from X_ne_zero)
  have ty : t < y := by
    constructor
    · intro r hr
      change axis r = 0 at hr
      change (axis r).eval 0 = 0
      rw [hr,eval_zero]
    · exact fun h => vt (h vy)
  have low (p : PrimeSpectrum R) (hp : p ≤ y) : t ≤ p := by
    intro r hr
    change r.val.1 = 0 at hr
    have ev : ∀ᶠ n in atTop, r.val.2 n = r.val.1.eval 0 := r.property
    rw [hr,eval_zero] at ev
    let u : R := ⟨(1,fun n => if r.val.2 n = 0 then 1 else 0),by
      change ∀ᶠ n in atTop, (if r.val.2 n = 0 then (1:ℚ) else 0) = (1:ℚ[X]).eval 0
      filter_upwards [ev] with n hn
      simp [hn]⟩
    have e : r*u = 0 := by
      apply Subtype.ext
      apply Prod.ext
      · change r.val.1 * 1 = 0
        simp [hr]
      · funext n
        change r.val.2 n * (if r.val.2 n = 0 then 1 else 0) = 0
        split <;> simp_all only [mul_zero,mul_one]
    apply (p.isPrime.mem_or_mem (e.symm ▸ p.asIdeal.zero_mem : r*u ∈ p.asIdeal)).resolve_right
    intro hu
    have h : (1:ℚ[X]).eval 0 = 0 := hp hu
    simp at h
  have transfer (p : PrimeSpectrum R) (hp : p ≤ y) (r s : R) (e : axis r = axis s)
      (h : r ∈ p.asIdeal) : s ∈ p.asIdeal := by
    have m : s-r ∈ t.asIdeal := (show axis (s-r) = 0 by rw [map_sub,e,sub_self])
    simpa using p.asIdeal.add_mem (low p hp m) h
  have closed (p : ClosedPart) (hp : p.val ≤ y) : p.val = y := by
    apply le_antisymm hp
    intro r hr
    change (axis r).eval 0 = 0 at hr
    obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (show IsRoot (axis r) 0 from hr)
    simp only [map_zero,sub_zero] at hq
    apply transfer _ hp (v * extP q) r
    · rw [map_mul,hq]
      rfl
    · exact p.val.asIdeal.mul_mem_right _ p.property
  refine ⟨RingHom.ker_isMaximal_of_surjective origin ?_,⟨t,ty,?_⟩,closed,?_,?_⟩
  · exact fun a => ⟨extP (C a),show (C a).eval 0 = a from eval_C⟩
  · intro p hp
    apply le_antisymm _ (low p hp.le)
    intro r hr
    change axis r = 0
    by_contra hn
    obtain ⟨q,hq,nd⟩ := (axis r).exists_eq_pow_rootMultiplicity_mul_and_not_dvd hn 0
    simp only [map_zero,sub_zero] at hq
    have m := transfer p hp.le r (v ^ (axis r).rootMultiplicity 0 * extP q)
      (by rw [map_mul,map_pow]; exact hq) hr
    rcases p.isPrime.mem_or_mem m with a|a
    · exact hp.ne (closed ⟨p,p.isPrime.mem_of_pow_mem _ a⟩ hp.le)
    · exact nd (dvd_iff_isRoot.mpr (show q.eval 0 = 0 from hp.le a))
  · have zero (f : Sections ClosedPart (fun p => p.val)) (p : ClosedPart) : f.val p = 0 := by
      by_cases h : p.val = y
      · obtain ⟨r,hr,l⟩ := f.property.1 p
        change r ∉ p.val.asIdeal at hr
        rw [h] at hr
        obtain ⟨n,hn⟩ := (show ∀ᶠ n in atTop, r.val.2 n = r.val.1.eval 0 from r.property).exists
        let ev : R →+* ℚ := {
          toFun := fun a => a.val.2 n
          map_zero' := rfl
          map_one' := rfl
          map_add' := fun _ _ => rfl
          map_mul' := fun _ _ => rfl }
        let q : ClosedPart := ⟨⟨RingHom.ker ev,RingHom.ker_isPrime _⟩,rfl⟩
        have ne : q.val ≠ y := by
          intro eq
          let u : R := ⟨(0,fun j => if n = j then 1 else 0),by
            change ∀ᶠ j in atTop, (if n = j then (1:ℚ) else 0) = (0:ℚ[X]).eval 0
            filter_upwards [eventually_gt_atTop n] with j hj
            simp [hj.ne]⟩
          have a : u ∈ y.asIdeal := (show (0:ℚ[X]).eval 0 = 0 by simp)
          rw [← eq] at a
          change (if n = n then (1:ℚ) else 0) = 0 at a
          simp at a
        exact (l q (fun e => hr (hn.symm.trans e))).symm.trans (f.property.2 q ne)
      · exact f.property.2 p h
    exact ⟨fun f g => Subtype.ext (funext fun p => (zero f p).trans (zero g p).symm)⟩
  · let f (z : ZMod 2) : Sections LocalPart (fun p => p.val.val) :=
      ⟨fun _ => z,fun p => ⟨1,p.val.val.isPrime.one_notMem,fun _ _ => rfl⟩,
        fun p h => (h (closed p.val p.property)).elim⟩
    exact ⟨f 0,f 1,fun h => zero_ne_one
      (congrArg (fun g : Sections LocalPart (fun p => p.val.val) => g.val ⟨⟨y,vy⟩,le_rfl⟩) h)⟩
