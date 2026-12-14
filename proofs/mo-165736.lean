import OMAStatements.S_mo_165736
import Mathlib

/-!
Surjectivity excludes the extreme cuts. Shear across the cut at p.
For a line this preserves the last coordinate, and for a plane it fixes
the first basis vector. The resulting flags recover the shear parameter.
-/

open OMA.S_mo_165736 in
theorem OMA.solution : type_of% @OMA.S_mo_165736.main := by
  classical
  intro D _ _ p q onto small
  let e : Fin 3 → Vec := fun i k => if k = i then 1 else 0
  have en (i : Fin 3) : e i ≠ 0 := by
    intro h
    simpa [e] using congrFun h i
  have last (x : Vec) : pairing (e 2) x = x 2 := by
    simp [pairing, e]
  have hq : q.val.val < 3 := by
    obtain ⟨⟨F, ⟨g, hg⟩, _, hb⟩⟩ := (onto 0 (e 2)).mpr (by rw [last]; rfl)
    rw [hg q] at hb
    by_contra! h
    obtain ⟨v, hv⟩ := g.surjective (e 2)
    have bad := hb (e 2) ⟨v, fun i hi => by omega, hv⟩
    rw [last] at bad
    simp [e] at bad
  have hp : 0 < p.val.val := by
    obtain ⟨⟨F, ⟨g, hg⟩, ha, _⟩⟩ := (onto (e 0) 0).mpr (by simp [pairing])
    rw [hg p] at ha
    obtain ⟨v, hv, he⟩ := ha
    by_contra! h
    have vz : v = 0 := funext fun i => hv i (by omega)
    rw [vz, map_zero] at he
    exact en 0 he.symm
  have hu : p.val.val ≤ 2 := by
    by_contra! h
    have bad := (onto (e 2) (e 2)).mp (by
      let g := LinearEquiv.refl ℂ Vec
      refine ⟨⟨fun k => cut g k.val, ⟨g, fun _ => rfl⟩,
        ⟨e 2, fun i hi => by omega, rfl⟩, ?_⟩⟩
      rintro _ ⟨v, hv, rfl⟩
      rw [last]
      exact hv 2 (by simp; omega))
    rw [last] at bad
    simp [e] at bad
  have shear (i j : Fin 3) (hne : i ≠ j) (t : ℂ) :
      ∃ g : Vec ≃ₗ[ℂ] Vec, ∀ v k, g v k = v k + t * v i * e j k := by
    refine ⟨{
      toFun := fun v k => v k + t * v i * e j k
      invFun := fun v k => v k - t * v i * e j k
      map_add' := by
        intro x y
        funext k
        simp only [Pi.add_apply]
        ring
      map_smul' := by
        intro c x
        funext k
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring
      left_inv := by
        intro x
        funext k
        simp [e, hne]
      right_inv := by
        intro x
        funext k
        simp [e, hne]
    }, fun _ _ => rfl⟩
  have many (i j : Fin 3) (hi : i.val < p.val.val) (hj : p.val.val ≤ j.val)
      (a b : Vec) (hab : pairing b a = 0) (hc : orbitCodim a b ≤ 2)
      (good : ∀ (t : ℂ) (g : Vec ≃ₗ[ℂ] Vec),
        (∀ v k, g v k = v k + t * v i * e j k) →
        a ∈ cut g p.val ∧ ∀ x ∈ cut g q.val, pairing b x = 0) : False := by
    have hne : i ≠ j := by intro h; subst j; omega
    choose g hg using shear i j hne
    let f : ℂ → Fiber D p q a b := fun t =>
      ⟨fun k => cut (g t) k.val, ⟨g t, fun _ => rfl⟩, good t (g t) (hg t)⟩
    have inj : Function.Injective f := by
      intro t u he
      have eq : cut (g t) p.val = cut (g u) p.val :=
        congrArg (fun z : Fiber D p q a b => z.val p) he
      have hm : g t (e i) ∈ cut (g u) p.val := by
        rw [← eq]
        refine ⟨e i, ?_, rfl⟩
        intro k hk
        exact if_neg (show k ≠ i by intro h; subst k; omega)
      obtain ⟨v, hv, hvu⟩ := hm
      have vi := congrFun hvu i
      have vj := congrFun hvu j
      simp [hg, e, hne] at vi
      simp [hg, hv j hj, vi, e, Ne.symm hne] at vj
      exact vj.symm
    have : Finite (Fiber D p q a b) := small a b hab hc
    have : Finite ℂ := Finite.of_injective f inj
    exact not_finite ℂ
  by_cases h : p.val.val = 1
  · apply many 0 1 (by simp [h]) (by simp [h]) 0 (e 2) (by rw [last]; rfl)
      (by simp [orbitCodim, en])
    intro t g hg
    refine ⟨⟨0, fun _ _ => rfl, map_zero g⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    rw [last, hg, hv 2 (by simp; omega)]
    simp [e]
  · have h2 : p.val.val = 2 := by omega
    apply many 1 2 (by simp [h2]) (by simp [h2]) (e 0) 0 (by simp [pairing])
      (by simp [orbitCodim, en])
    intro t g hg
    refine ⟨⟨e 0, ?_, ?_⟩, by simp [pairing]⟩
    · intro k hk
      exact if_neg (show k ≠ 0 by intro he; subst k; simp [h2] at hk)
    · funext k
      simp [hg, e]
