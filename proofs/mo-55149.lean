import OMAStatements.S_mo_55149
import Mathlib

/-!
Every algebra automorphism f of A L fixes the unit e1 and the idempotent e2 (the other
idempotents are ruled out by injectivity and, for e1 - e2, by Nontrivial L), and maps inl L
into inl L (elements killed by e2 and squaring to zero). So f restricts to a Lie automorphism
of L; conversely a Lie automorphism extends by the identity on ℝ × ℝ.
-/

open OMA.S_mo_55149 in
theorem OMA.solution : type_of% @OMA.S_mo_55149.main := by
  intro L _ _ _
  have hr : ∀ x : A L, mulA x (e1 L) = x := by
    rintro ⟨⟨a, b⟩, l⟩
    simp [mulA, e1]
  have hl : ∀ x : A L, mulA (e1 L) x = x := by
    rintro ⟨⟨a, b⟩, l⟩
    simp [mulA, e1]
  have hA : ∀ φ : AlgAut L, φ.toLinEquiv (e1 L) = e1 L := by
    intro φ
    calc φ.toLinEquiv (e1 L)
        = mulA (φ.toLinEquiv (e1 L)) (φ.toLinEquiv (φ.toLinEquiv.symm (e1 L))) := by
          rw [LinearEquiv.apply_symm_apply, hr]
      _ = e1 L := by rw [← φ.map_mul', hl, LinearEquiv.apply_symm_apply]
  have he22 : mulA (e2 L) (e2 L) = e2 L := by simp [mulA, e2]
  have hkey : ∀ y : A L, ∃ t : ℝ, mulA (e2 L) y = t • e2 L := by
    rintro ⟨⟨c, d⟩, m⟩
    exact ⟨c + d, by simp [mulA, e2]⟩
  have hB : ∀ φ : AlgAut L, φ.toLinEquiv (e2 L) = e2 L := by
    intro φ
    have hidem : mulA (φ.toLinEquiv (e2 L)) (φ.toLinEquiv (e2 L)) = φ.toLinEquiv (e2 L) := by
      rw [← φ.map_mul', he22]
    have hkey' : ∀ y : A L, ∃ t : ℝ, mulA (φ.toLinEquiv (e2 L)) y = t • φ.toLinEquiv (e2 L) := by
      intro y
      obtain ⟨t, ht⟩ := hkey (φ.toLinEquiv.symm y)
      refine ⟨t, ?_⟩
      calc mulA (φ.toLinEquiv (e2 L)) y
          = mulA (φ.toLinEquiv (e2 L)) (φ.toLinEquiv (φ.toLinEquiv.symm y)) := by
            rw [LinearEquiv.apply_symm_apply]
        _ = φ.toLinEquiv (mulA (e2 L) (φ.toLinEquiv.symm y)) := (φ.map_mul' _ _).symm
        _ = t • φ.toLinEquiv (e2 L) := by rw [ht, map_smul]
    suffices H : ∀ p : A L, φ.toLinEquiv (e2 L) = p → p = e2 L from H _ rfl
    rintro ⟨⟨a, b⟩, l⟩ hp
    rw [hp] at hidem hkey'
    have h1 : a * a = a := congrArg (fun x : A L => x.1.1) hidem
    have h2 : a * b + b * a + b * b = b := congrArg (fun x : A L => x.1.2) hidem
    have h3 : a • l + a • l + ⁅l, l⁆ = l := congrArg (fun x : A L => x.2) hidem
    rw [lie_self, add_zero] at h3
    have ha : a * (a - 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp ha with ha | ha
    · subst ha
      rw [zero_smul, add_zero] at h3
      subst h3
      have hb : b * (b - 1) = 0 := by linear_combination h2
      rcases mul_eq_zero.mp hb with hb | hb
      · subst hb
        have h0 : e2 L = 0 := φ.toLinEquiv.injective (hp.trans (map_zero φ.toLinEquiv).symm)
        have h' : (1 : ℝ) = 0 := congrArg (fun x : A L => x.1.2) h0
        exact absurd h' one_ne_zero
      · obtain rfl : b = 1 := by linarith
        rfl
    · obtain rfl : a = 1 := by linarith
      rw [one_smul] at h3
      have hl0 : l = 0 := add_left_cancel (h3.trans (add_zero l).symm)
      subst hl0
      have hb : b * (b + 1) = 0 := by linear_combination h2
      rcases mul_eq_zero.mp hb with hb | hb
      · subst hb
        have h0 : e2 L = e1 L := φ.toLinEquiv.injective (hp.trans (hA φ).symm)
        have h' : (1 : ℝ) = 0 := congrArg (fun x : A L => x.1.2) h0
        exact absurd h' one_ne_zero
      · obtain rfl : b = -1 := by linarith
        obtain ⟨m0, hm0⟩ := exists_ne (0 : L)
        obtain ⟨t, ht⟩ := hkey' (inl m0)
        have h5 := congrArg (fun x : A L => x.2) ht
        simp [mulA, inl, hm0] at h5
  have hC : ∀ (φ : AlgAut L) (l : L), φ.toLinEquiv (inl l) = inl (φ.toLinEquiv (inl l)).2 := by
    intro φ l
    have h1 : mulA (e2 L) (φ.toLinEquiv (inl l)) = 0 := by
      have h0 : mulA (e2 L) (inl l) = 0 := by simp [mulA, e2, inl]
      rw [← hB φ, ← φ.map_mul', h0, map_zero]
    have h2 : mulA (φ.toLinEquiv (inl l)) (φ.toLinEquiv (inl l)) = 0 := by
      have h0 : mulA (inl l) (inl l) = (0 : A L) := by simp [mulA, inl]
      rw [← φ.map_mul', h0, map_zero]
    revert h1 h2
    generalize φ.toLinEquiv (inl l) = x
    obtain ⟨⟨c, d⟩, m⟩ := x
    intro h1 h2
    have h1' : 0 * d + 1 * c + 1 * d = 0 := congrArg (fun x : A L => x.1.2) h1
    have h2' : c * c = 0 := congrArg (fun x : A L => x.1.1) h2
    have hc : c = 0 := mul_self_eq_zero.mp h2'
    subst hc
    have hd : d = 0 := by linarith
    subst hd
    rfl
  have hCex : ∀ (φ : AlgAut L) (l : L), ∃ m : L, φ.toLinEquiv (inl l) = inl m :=
    fun φ l => ⟨_, hC φ l⟩
  have hsymm : ∀ φ : AlgAut L, ∀ x y : A L,
      φ.toLinEquiv.symm (mulA x y) = mulA (φ.toLinEquiv.symm x) (φ.toLinEquiv.symm y) := by
    intro φ x y
    apply φ.toLinEquiv.injective
    simp only [φ.map_mul', LinearEquiv.apply_symm_apply]
  have hext : ∀ φ φ' : AlgAut L, φ.toLinEquiv = φ'.toLinEquiv → φ = φ' := by
    rintro ⟨f, _⟩ ⟨g, _⟩ h
    obtain rfl : f = g := h
    rfl
  have hinl_add : ∀ x y : L, inl (x + y) = (inl x + inl y : A L) := by
    intro x y
    simp [inl]
  have hinl_smul : ∀ (c : ℝ) (x : L), inl (c • x) = (c • inl x : A L) := by
    intro c x
    simp [inl]
  have hinl_lie : ∀ x y : L, inl ⁅x, y⁆ = mulA (inl x) (inl y) := by
    intro x y
    simp [inl, mulA]
  have hinl2 : ∀ m : L, (inl m).2 = m := fun _ => rfl
  obtain ⟨e, he⟩ : ∃ e : AlgAut L ≃ (L ≃ₗ⁅ℝ⁆ L),
      ∀ (φ : AlgAut L) (l : L), φ.toLinEquiv (inl l) = inl (e φ l) := by
    refine ⟨{ toFun := fun φ =>
                { toFun := fun l => (φ.toLinEquiv (inl l)).2
                  map_add' := fun x y => by
                    show (φ.toLinEquiv (inl (x + y))).2
                      = (φ.toLinEquiv (inl x)).2 + (φ.toLinEquiv (inl y)).2
                    rw [hinl_add, map_add, Prod.snd_add]
                  map_smul' := fun c x => by
                    show (φ.toLinEquiv (inl (c • x))).2 = (RingHom.id ℝ) c • (φ.toLinEquiv (inl x)).2
                    rw [hinl_smul, map_smul, Prod.smul_snd, RingHom.id_apply]
                  map_lie' := fun {x y} => by
                    obtain ⟨u, hu⟩ := hCex φ x
                    obtain ⟨v, hv⟩ := hCex φ y
                    show (φ.toLinEquiv (inl ⁅x, y⁆)).2
                      = ⁅(φ.toLinEquiv (inl x)).2, (φ.toLinEquiv (inl y)).2⁆
                    rw [hinl_lie, φ.map_mul', hu, hv, ← hinl_lie, hinl2, hinl2, hinl2]
                  invFun := fun l => (φ.toLinEquiv.symm (inl l)).2
                  left_inv := fun l => by
                    obtain ⟨u, hu⟩ := hCex φ l
                    show (φ.toLinEquiv.symm (inl (φ.toLinEquiv (inl l)).2)).2 = l
                    rw [hu, hinl2, ← hu, LinearEquiv.symm_apply_apply, hinl2]
                  right_inv := fun l => by
                    obtain ⟨u, hu⟩ := hCex ⟨φ.toLinEquiv.symm, hsymm φ⟩ l
                    have hu' : φ.toLinEquiv.symm (inl l) = inl u := hu
                    show (φ.toLinEquiv (inl (φ.toLinEquiv.symm (inl l)).2)).2 = l
                    rw [hu', hinl2, ← hu', LinearEquiv.apply_symm_apply, hinl2] }
              invFun := fun ψ => ⟨(LinearEquiv.refl ℝ (ℝ × ℝ)).prodCongr ψ.toLinearEquiv, by
                have hψ : ∀ l m : L,
                    ψ.toLinearEquiv ⁅l, m⁆ = ⁅ψ.toLinearEquiv l, ψ.toLinearEquiv m⁆ :=
                  fun l m => LieHom.map_lie ψ.toLieHom l m
                rintro ⟨⟨a, b⟩, l⟩ ⟨⟨c, d⟩, m⟩
                show ((a * c, a * d + b * c + b * d),
                    ψ.toLinearEquiv (a • m + c • l + ⁅l, m⁆))
                  = ((a * c, a * d + b * c + b * d),
                    a • ψ.toLinearEquiv m + c • ψ.toLinearEquiv l
                      + ⁅ψ.toLinearEquiv l, ψ.toLinearEquiv m⁆)
                rw [map_add, map_add, map_smul, map_smul, hψ]⟩
              left_inv := fun φ => hext _ _ (LinearEquiv.ext fun x => by
                obtain ⟨⟨a, b⟩, l⟩ := x
                obtain ⟨u, hu⟩ := hCex φ l
                have hx : (((a, b), l) : A L) = a • e1 L + b • e2 L + inl l := by
                  simp [e1, e2, inl]
                show ((a, b), (φ.toLinEquiv (inl l)).2) = φ.toLinEquiv ((a, b), l)
                rw [hx, map_add, map_add, map_smul, map_smul, hA, hB, hu]
                simp [e1, e2, inl])
              right_inv := fun ψ => LieEquiv.ext fun _ => rfl }, fun φ l => hC φ l⟩
  refine ⟨e, fun φ ψ => LieEquiv.ext fun l => ?_, fun φ => ⟨hA φ, hB φ⟩,
    fun ψ => ⟨e.symm ψ, ⟨e.apply_symm_apply ψ, fun l => ?_⟩, fun φ' hφ' => ?_⟩⟩
  · have h := he (AlgAut.comp φ ψ) l
    have h2 : (AlgAut.comp φ ψ).toLinEquiv (inl l) = inl ((e φ).trans (e ψ) l) := by
      show ψ.toLinEquiv (φ.toLinEquiv (inl l)) = _
      rw [he φ l, he ψ, LieEquiv.trans_apply]
    exact congrArg Prod.snd (h.symm.trans h2)
  · rw [he, e.apply_symm_apply]
  · rw [← hφ'.1, e.symm_apply_apply]
