import OMAStatements.S_mo_108438
import Mathlib

/-!
Average insertion of a vertex to contract positive degrees. Degree zero is cyclic.
Split each quotient into augmentation and residue, then diagonalize against
any enumeration by choosing one more binary digit at each stage.
-/

open OMA.S_mo_108438 in
theorem OMA.solution : type_of% @OMA.S_mo_108438.main := by
  classical
  have constant (G : Type) [Group G] (K : Type) [CommRing K]
      (x : BarCocycle G K 0) (σ : Fin 1 → G) :
      x.1.1 σ = x.1.1 (fun _ => 1) := by
    exact (congrArg x.1.1 (show σ = fun _ => σ 0 * 1 by
      funext i; rw [mul_one, Subsingleton.elim i 0])).trans (x.1.2 (σ 0) (fun _ => 1))
  have unitC (G : Type) [Group G] (K : Type) [CommRing K] (a : K) :
      ∃ x : BarCocycle G K 0, ∀ σ, x.1.1 σ = a :=
    ⟨⟨⟨fun _ => a, fun _ _ => rfl⟩, by funext σ; simp [barCoboundary, Fin.sum_univ_two]⟩,
      fun _ => rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ K _ h
    constructor
    · intro k f
      obtain ⟨u, hu⟩ := h
      let F (σ : Fin (k+1) → G) (a : G) := f.1.1 (Fin.cons a σ)
      refine ⟨⟨fun σ => (↑u⁻¹ : K) * ∑ a, F σ a, ?_⟩, ?_⟩
      · intro g σ
        dsimp only
        apply congrArg ((↑u⁻¹ : K) * ·)
        refine Fintype.sum_equiv (Equiv.mulLeft g).symm _ _ fun a => ?_
        change f.1.1 (Fin.cons a (fun i => g * σ i)) = f.1.1 (Fin.cons (g⁻¹ * a) σ)
        rw [← f.1.2 g (Fin.cons (g⁻¹ * a) σ)]
        apply congrArg f.1.1
        funext i
        cases i using Fin.cases <;> simp
      · apply Subtype.ext
        funext σ
        have step (a : G) : (∑ i : Fin (k+2), (-1 : K)^i.val *
            F (σ ∘ i.succAbove) a) = f.1.1 σ := by
          have e := congrFun f.2 (Fin.cons a σ)
          simp only [barCoboundary] at e
          rw [Fin.sum_univ_succ] at e
          have head : Fin.cons a σ ∘ (0 : Fin (k+3)).succAbove = σ := by
            funext i; simp
          simp only [head, Fin.val_zero, pow_zero, one_mul,
            Fin.cons_comp_succ_succAbove,
            Fin.val_succ, pow_succ, mul_neg_one, neg_mul, Finset.sum_neg_distrib] at e
          symm
          apply sub_eq_zero.mp
          rw [sub_eq_add_neg]
          exact e
        change (∑ i : Fin (k+2), (-1 : K)^i.val *
          (↑u⁻¹ * ∑ a, F (σ ∘ i.succAbove) a)) = f.1.1 σ
        simp_rw [mul_left_comm _ (↑u⁻¹ : K), ← Finset.mul_sum]
        rw [show (∑ i : Fin (k+2), (-1 : K)^i.val * ∑ a, F (σ ∘ i.succAbove) a) =
            ∑ a, ∑ i : Fin (k+2), (-1 : K)^i.val * F (σ ∘ i.succAbove) a by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]]
        simp only [step, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hu,
          ← mul_assoc, Units.inv_mul, one_mul]
    · refine ⟨{ toFun := fun x => x.1.1 (fun _ => 1)
                invFun := fun a => (unitC G K a).choose
                left_inv := fun x => Subtype.ext (Subtype.ext (funext fun σ =>
                  ((unitC G K _).choose_spec σ).trans (constant G K x σ).symm))
                right_inv := fun a => (unitC G K a).choose_spec _
                map_add' := fun _ _ => rfl }, fun _ => rfl⟩
  · intro n _ K _ _ hn
    rintro ⟨φ, hφ, h⟩
    obtain ⟨x, hx⟩ := unitC (Multiplicative (ZMod n)) K 1
    have gen (v : ZMod n → K) : ∃ c : K, ∀ j, v j = c * φ x j := by
      obtain ⟨y, rfl⟩ := hφ.2 v
      refine ⟨_, h (y.1.1 (fun _ => 1)) x y ?_⟩
      intro σ
      rw [hx, mul_one, constant _ _ y]
    have : Fact (1 < n) := ⟨hn⟩
    obtain ⟨a, ha⟩ := gen (fun _ => 1)
    obtain ⟨b, hb⟩ := gen (fun j => if j = 0 then 1 else 0)
    have eq (j : ZMod n) : (if j = 0 then (1 : K) else 0) * a = b := by
      rw [hb j, mul_assoc, mul_comm (φ x j), ← ha, mul_one]
    have h0 := eq 0
    have h1 := eq 1
    simp at h0 h1
    simp [h0, ← h1] at ha
  have level (k : ℕ) : ∃ e : RepRingZ2Mod k ≃+ (ℤ × ZMod (2^k)),
      ∀ x : RepRingZ2, e (Quot.mk _ x) = (x.a + x.b, (x.b : ZMod (2^k))) := by
    let l : RepRingZ2Mod k → ℤ × ZMod (2^k) :=
      Quot.lift (fun x => (x.a + x.b, (x.b : ZMod (2^k)))) (by
        rintro x y ⟨hs, hd⟩
        refine Prod.ext hs (Eq.symm ?_)
        rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
        simpa using hd)
    have inj : Function.Injective l := by
      intro x y
      induction x using Quot.inductionOn with
      | _ x =>
        induction y using Quot.inductionOn with
        | _ y =>
          intro h
          apply Quot.sound
          refine ⟨congrArg Prod.fst h, ?_⟩
          have e : (y.b : ZMod (2^k)) = x.b := congrArg Prod.snd h.symm
          rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at e
          simpa using e
    have sur : Function.Surjective l := by
      rintro ⟨a,b⟩
      refine ⟨Quot.mk _ ⟨a - b.val, b.val⟩, ?_⟩
      change (a - (b.val : ℤ) + b.val, ((b.val : ℤ) : ZMod (2^k))) = _
      simp
    refine ⟨{ Equiv.ofBijective l ⟨inj,sur⟩ with map_add' := ?_ }, fun _ => rfl⟩
    intro x y
    induction x using Quot.inductionOn with
    | _ x =>
      induction y using Quot.inductionOn with
      | _ y =>
        apply Prod.ext
        · change x.a + y.a + (x.b + y.b) = x.a + x.b + (y.a + y.b)
          omega
        · exact Int.cast_add _ _
  choose e he using level
  let red (k : ℕ) := ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2^k))
  have proj (k : ℕ) (x : RepRingZ2Mod (k+1)) :
      e k (repModProj k x) = ((e (k+1) x).1, red k (e (k+1) x).2) := by
    induction x using Quot.inductionOn with
    | _ x =>
      change e k (Quot.mk _ x) = _
      rw [he, he]
      simp
  have compat (x : RepRingZ2Hat) (k : ℕ) := (proj k (x.1 (k+1))).symm.trans
    (congrArg (e k) (x.2 k))
  have fst (x : RepRingZ2Hat) (k : ℕ) : (e k (x.1 k)).1 = (e 0 (x.1 0)).1 := by
    induction k with
    | zero => rfl
    | succ k ih => exact (congrArg Prod.fst (compat x k)).trans ih
  let E : RepRingZ2Hat ≃+ (ℤ × Padic2Int) :=
    { toFun := fun x => ((e 0 (x.1 0)).1,
        ⟨fun k => (e k (x.1 k)).2, fun k => congrArg Prod.snd (compat x k)⟩)
      invFun := fun y => ⟨fun k => (e k).symm (y.1, y.2.1 k), by
        intro k
        apply (e k).injective
        rw [proj, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
        exact Prod.ext rfl (y.2.2 k)⟩
      left_inv := by
        intro x
        apply Subtype.ext
        funext k
        apply (e k).injective
        change e k ((e k).symm (_, _)) = _
        rw [AddEquiv.apply_symm_apply]
        exact Prod.ext (fst x k).symm rfl
      right_inv := by
        intro y
        apply Prod.ext
        · exact congrArg (fun p : ℤ × ZMod (2^0) => p.1) ((e 0).apply_symm_apply (y.1, y.2.1 0))
        · exact Subtype.ext (funext fun k =>
            congrArg Prod.snd ((e k).apply_symm_apply (y.1, y.2.1 k)))
      map_add' := fun x y => Prod.ext (congrArg (fun p : ℤ × ZMod (2^0) => p.1) (map_add (e 0) (x.1 0) (y.1 0)))
        (Subtype.ext (funext fun k => congrArg Prod.snd (map_add (e k) (x.1 k) (y.1 k)))) }
  have inj : Function.Injective repCompletionMap := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    have H (k : ℕ) : (a+b, (b : ZMod (2^k))) = (c+d, (d : ZMod (2^k))) :=
      (he k ⟨a,b⟩).symm.trans ((congrArg (fun x : RepRingZ2Hat => e k (x.1 k)) h).trans
        (he k ⟨c,d⟩))
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt |d-b| (by decide : (1 : ℤ) < 2)
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub b d (2^k)).mp (congrArg Prod.snd (H k))
    have hs : a+b = c+d := congrArg Prod.fst (H k)
    simp only [Nat.cast_pow, Nat.cast_ofNat] at hd
    have : d-b = 0 := by
      by_contra hn
      apply hk.not_ge
      apply Int.le_of_dvd (abs_pos.mpr hn)
      rcases le_total 0 (d-b) with hh | hh
      · rwa [abs_of_nonneg hh]
      · rw [abs_of_nonpos hh]; exact dvd_neg.mpr hd
    congr 1 <;> omega
  have no (f : RepRingZ2 → RepRingZ2Hat) : ¬ Function.Surjective f := by
    intro hf
    let _ : Countable RepRingZ2 := Function.Injective.countable
      (f := fun x : RepRingZ2 => (x.a,x.b)) (by rintro ⟨a,b⟩ ⟨c,d⟩; simp)
    obtain ⟨g,hg⟩ := exists_surjective_nat RepRingZ2
    let v (k : ℕ) := (E (f (g k))).2.1 (k+1)
    have next (k : ℕ) (x : ZMod (2^k)) : ∃ y, red k y = x ∧ y ≠ v k := by
      let z : ZMod (2^(k+1)) := x.val
      have hz : red k z = x := by simp [z]
      by_cases h : z = v k
      · refine ⟨z + ↑(2^k : ℕ), ?_, ?_⟩
        · rw [map_add, hz, map_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr dvd_rfl, add_zero]
        · rw [← h, ne_eq, add_eq_left, ZMod.natCast_eq_zero_iff]
          exact Nat.not_dvd_of_pos_of_lt (by positivity) (pow_lt_pow_right₀ (by decide) k.lt_succ_self)
      · exact ⟨z,hz,h⟩
    let t : ∀ k : ℕ, ZMod (2^k) := Nat.rec (motive := fun k => ZMod (2^k)) 0
      (fun k x => (next k x).choose)
    let y : Padic2Int := ⟨t, fun k => (next k (t k)).choose_spec.1⟩
    obtain ⟨k,hk⟩ := (E.surjective.comp (hf.comp hg)) (0,y)
    exact (next k (t k)).choose_spec.2
      (congrArg (fun p : ℤ × Padic2Int => p.2.1 (k+1)) hk.symm)
  exact ⟨⟨E⟩, inj, no _, fun ⟨f,h⟩ => no f h.2⟩
