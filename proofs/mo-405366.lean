import OMAStatements.S_mo_405366
import Mathlib

/-!
The statement is false.  Let `D = ℚ[ε]` be the dual numbers and `A` the algebra of upper triangular
`2 × 2` matrices over `D`.  It is connected (a central idempotent is a scalar idempotent of `D`).
The two diagonal entries give ring maps `π₁, π₂ : A → D`, hence two one-dimensional modules
`S₁, S₂` (through `D → ℚ`).  Both have the non-split self-extension `D` (through `πᵢ`).  But every
extension `0 → S₂ → E → S₁ → 0` splits: if `p x = 1` and `e₁ = diag(1, 0)` then `c ↦ c • e₁ x` is a
section, because every `t ∈ A e₁` whose `(0,0)` entry is nilpotent satisfies `t x ∈ S₂` and
`t x = e₁ (t x) = 0`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405366.main) := by
  intro h
  have hfinD : Module.Finite ℚ (TrivSqZeroExt ℚ ℚ) := inferInstanceAs (Module.Finite ℚ (ℚ × ℚ))
  -- facts about the dual numbers
  obtain ⟨f, hf⟩ : ∃ f : TrivSqZeroExt ℚ ℚ →+* ℚ, ∀ x, f x = x.fst :=
    ⟨(TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom, fun x => rfl⟩
  have hfε : f (TrivSqZeroExt.inr 1) = 0 := (hf _).trans rfl
  have hinr : ∀ (x : TrivSqZeroExt ℚ ℚ) (c : ℚ),
      x * TrivSqZeroExt.inr c = TrivSqZeroExt.inr (x.fst * c) := by
    intro x c
    apply TrivSqZeroExt.ext
    · show x.fst * 0 = 0
      exact mul_zero _
    · show x.fst * c + x.snd * 0 = x.fst * c
      ring
  have hidem : ∀ x : TrivSqZeroExt ℚ ℚ, x * x = x → x = 0 ∨ x = 1 := by
    intro x hx
    have h1 : x.fst * x.fst = x.fst := congrArg TrivSqZeroExt.fst hx
    have h2 : x.fst * x.snd + x.snd * x.fst = x.snd := congrArg TrivSqZeroExt.snd hx
    have h3 : x.fst * (x.fst - 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp h3 with h0 | h0
    · left
      apply TrivSqZeroExt.ext
      · exact h0
      · show x.snd = 0
        rw [h0] at h2
        linarith
    · right
      have h4 : x.fst = 1 := by linarith
      apply TrivSqZeroExt.ext
      · exact h4
      · show x.snd = 0
        rw [h4] at h2
        linarith
  -- the algebra of upper triangular matrices
  obtain ⟨A, hA⟩ : ∃ A : Subalgebra ℚ (Matrix (Fin 2) (Fin 2) (TrivSqZeroExt ℚ ℚ)),
      ∀ x, x ∈ A ↔ x 1 0 = 0 :=
    ⟨{ carrier := {x | x 1 0 = 0}
       mul_mem' := by
         intro a b ha hb
         have ha' : a 1 0 = 0 := ha
         have hb' : b 1 0 = 0 := hb
         show (a * b) 1 0 = 0
         rw [Matrix.mul_apply, Fin.sum_univ_two, ha', hb', zero_mul, mul_zero, add_zero]
       one_mem' := show (1 : Matrix (Fin 2) (Fin 2) (TrivSqZeroExt ℚ ℚ)) 1 0 = 0 from
         Matrix.one_apply_ne (by decide)
       add_mem' := by
         intro a b ha hb
         have ha' : a 1 0 = 0 := ha
         have hb' : b 1 0 = 0 := hb
         show a 1 0 + b 1 0 = 0
         rw [ha', hb', add_zero]
       zero_mem' := rfl
       algebraMap_mem' := by
         intro r
         show (algebraMap ℚ (Matrix (Fin 2) (Fin 2) (TrivSqZeroExt ℚ ℚ)) r) 1 0 = 0
         rw [Matrix.algebraMap_matrix_apply]
         exact if_neg (by decide) }, fun x => Iff.rfl⟩
  have hfinA : Module.Finite ℚ A :=
    Module.Finite.of_injective A.val.toLinearMap Subtype.val_injective
  obtain ⟨π1, hπ1⟩ : ∃ π1 : A →+* TrivSqZeroExt ℚ ℚ, ∀ a : A, π1 a = a.1 0 0 :=
    ⟨{ toFun := fun a => a.1 0 0
       map_one' := Matrix.one_apply_eq 0
       map_mul' := by
         intro a b
         show (a.1 * b.1) 0 0 = a.1 0 0 * b.1 0 0
         rw [Matrix.mul_apply, Fin.sum_univ_two, (hA b.1).mp b.2, mul_zero, add_zero]
       map_zero' := rfl
       map_add' := fun _ _ => rfl }, fun a => rfl⟩
  obtain ⟨π2, hπ2⟩ : ∃ π2 : A →+* TrivSqZeroExt ℚ ℚ, ∀ a : A, π2 a = a.1 1 1 :=
    ⟨{ toFun := fun a => a.1 1 1
       map_one' := Matrix.one_apply_eq 1
       map_mul' := by
         intro a b
         show (a.1 * b.1) 1 1 = a.1 1 1 * b.1 1 1
         rw [Matrix.mul_apply, Fin.sum_univ_two, (hA a.1).mp a.2, zero_mul, zero_add]
       map_zero' := rfl
       map_add' := fun _ _ => rfl }, fun a => rfl⟩
  obtain ⟨β, hβd⟩ : ∃ β : A → TrivSqZeroExt ℚ ℚ, ∀ a : A, β a = a.1 0 1 :=
    ⟨fun a => a.1 0 1, fun a => rfl⟩
  have hβ : ∀ a b : A, β (a * b) = π1 a * β b + β a * π2 b := by
    intro a b
    rw [hβd, hβd, hβd, hπ1, hπ2]
    show (a.1 * b.1) 0 1 = a.1 0 0 * b.1 0 1 + a.1 0 1 * b.1 1 1
    rw [Matrix.mul_apply, Fin.sum_univ_two]
  have hβ0 : β 0 = 0 := (hβd 0).trans rfl
  have hβ1 : β 1 = 0 := (hβd 1).trans (Matrix.one_apply_ne (by decide))
  have hext : ∀ a b : A, π1 a = π1 b → β a = β b → π2 a = π2 b → a = b := by
    intro a b h00 h01 h11
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j
    · exact (hπ1 a).symm.trans (h00.trans (hπ1 b))
    · exact (hβd a).symm.trans (h01.trans (hβd b))
    · exact ((hA _).mp a.2).trans ((hA _).mp b.2).symm
    · exact (hπ2 a).symm.trans (h11.trans (hπ2 b))
  have hmk : ∀ x b y : TrivSqZeroExt ℚ ℚ, ∃ a : A, π1 a = x ∧ β a = b ∧ π2 a = y :=
    fun x b y => ⟨⟨!![x, b; 0, y], (hA _).mpr rfl⟩, (hπ1 _).trans rfl, (hβd _).trans rfl,
      (hπ2 _).trans rfl⟩
  obtain ⟨e1, he1a, he1b, he1c⟩ := hmk 1 0 0
  obtain ⟨n12, hn1, hn2, hn3⟩ := hmk 0 1 0
  have he1mul : ∀ t : A, π2 t = 0 → e1 * t = t := by
    intro t ht
    apply hext
    · rw [map_mul, he1a, one_mul]
    · rw [hβ, he1a, he1b, ht, one_mul, zero_mul, add_zero]
    · rw [map_mul, he1c, zero_mul, ht]
  have hχalg : ∀ (π : A →+* TrivSqZeroExt ℚ ℚ) (c : ℚ), f (π (algebraMap ℚ A c)) = c :=
    fun π c => RingHom.congr_fun
      (Subsingleton.elim ((f.comp π).comp (algebraMap ℚ A)) (RingHom.id ℚ)) c
  -- connectedness
  have hconn : OMA.S_mo_405366.IsConnectedAlgebra A := by
    unfold OMA.S_mo_405366.IsConnectedAlgebra
    refine ⟨⟨⟨0, 1, ?_⟩⟩, ?_⟩
    · intro h01
      have h3 := congrArg f (congrArg π1 h01)
      rw [map_zero, map_zero, map_one, map_one] at h3
      exact zero_ne_one h3
    · intro e hee hcomm
      have hb1 := congrArg β (hcomm e1)
      rw [hβ, hβ, he1a, he1b, he1c] at hb1
      have hbe : β e = 0 := by linear_combination -hb1
      have hb2 := congrArg β (hcomm n12)
      rw [hβ, hβ, hn1, hn2, hn3] at hb2
      have h12 : π1 e = π2 e := by linear_combination hb2
      have hid : π1 e * π1 e = π1 e := by rw [← map_mul, hee]
      rcases hidem _ hid with h0 | h1
      · left
        apply hext
        · rw [h0, map_zero]
        · rw [hbe, hβ0]
        · rw [← h12, h0, map_zero]
      · right
        apply hext
        · rw [h1, map_one]
        · rw [hbe, hβ1]
        · rw [← h12, h1, map_one]
  -- one-dimensional modules are indecomposable
  have hind : ∀ χ : A →+* ℚ,
      @OMA.S_mo_405366.IsIndecomposable A _ ℚ _ (Module.compHom ℚ χ) := by
    intro χ
    let _ : Module A ℚ := Module.compHom ℚ χ
    unfold OMA.S_mo_405366.IsIndecomposable
    refine ⟨inferInstance, ?_⟩
    intro P Q _ hinf
    by_cases hP : P = ⊥
    · left
      exact hP
    · right
      obtain ⟨x, hxP, hx0⟩ := (Submodule.ne_bot_iff P).mp hP
      rw [Submodule.eq_bot_iff]
      intro q hq
      have h1 : χ (algebraMap ℚ A (q / x)) * x ∈ P := P.smul_mem (algebraMap ℚ A (q / x)) hxP
      have h2 : χ (algebraMap ℚ A (q / x)) = q / x := RingHom.congr_fun
        (Subsingleton.elim (χ.comp (algebraMap ℚ A)) (RingHom.id ℚ)) (q / x)
      have h3 : q / x * x = q := by
        rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hx0, mul_one]
      rw [h2, h3] at h1
      have h4 : q ∈ P ⊓ Q := ⟨h1, hq⟩
      rw [hinf] at h4
      exact (Submodule.mem_bot A).mp h4
  -- non-split self-extensions
  have hself : ∀ π : A →+* TrivSqZeroExt ℚ ℚ, (∃ u : A, π u = TrivSqZeroExt.inr 1) →
      @OMA.S_mo_405366.HasNonSplitExt A _ ℚ ℚ _ (Module.compHom ℚ (f.comp π)) _
        (Module.compHom ℚ (f.comp π)) := by
    rintro π ⟨u, hu⟩
    let _ : Module A ℚ := Module.compHom ℚ (f.comp π)
    let _ : Module A (TrivSqZeroExt ℚ ℚ) := Module.compHom (TrivSqZeroExt ℚ ℚ) π
    unfold OMA.S_mo_405366.HasNonSplitExt
    refine ⟨TrivSqZeroExt ℚ ℚ, inferInstance, Module.compHom (TrivSqZeroExt ℚ ℚ) π,
      ⟨⟨TrivSqZeroExt.inr, ?_⟩, ?_⟩, ⟨⟨TrivSqZeroExt.fst, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro x y
      apply TrivSqZeroExt.ext
      · exact (add_zero (0 : ℚ)).symm
      · rfl
    · intro r c
      show TrivSqZeroExt.inr (f (π r) * c) = π r * TrivSqZeroExt.inr c
      rw [hinr, hf]
    · intro x y
      rfl
    · intro r x
      exact (congrArg (fun t => t * x.fst) (hf (π r))).symm
    · intro a b hab
      exact congrArg TrivSqZeroExt.snd hab
    · intro c
      exact ⟨TrivSqZeroExt.inl c, rfl⟩
    · ext x
      constructor
      · rintro ⟨c, rfl⟩
        exact LinearMap.mem_ker.mpr rfl
      · intro hx
        exact ⟨x.snd, TrivSqZeroExt.ext (LinearMap.mem_ker.mp hx).symm rfl⟩
    · rintro ⟨s, hs⟩
      have h1 : s (f (π u) * 1) = π u * s 1 := s.map_smul u 1
      rw [hu, hfε, zero_mul, map_zero] at h1
      have h2 : (s 1).fst = 1 := LinearMap.congr_fun hs 1
      have h3 := congrArg TrivSqZeroExt.snd h1
      have h4 : (0 : ℚ) = 0 * (s 1).snd + 1 * (s 1).fst := h3
      rw [h2] at h4
      norm_num at h4
  -- every extension of S₁ by S₂ splits
  have hsplit : ¬ @OMA.S_mo_405366.HasNonSplitExt A _ ℚ ℚ _ (Module.compHom ℚ (f.comp π1)) _
      (Module.compHom ℚ (f.comp π2)) := by
    intro hE
    obtain ⟨E, hE1, hE2, i, p, -, hp, hex, hns⟩ := hE
    have hi5 : ∀ n : ℚ, i (f (π2 e1) * n) = e1 • i n := by
      intro n
      let _ : Module A ℚ := Module.compHom ℚ (f.comp π2)
      exact i.map_smul e1 n
    let _ : Module A ℚ := Module.compHom ℚ (f.comp π1)
    obtain ⟨x, hx⟩ := hp 1
    have key : ∀ t : A, f (π1 t) = 0 → π2 t = 0 → t • x = 0 := by
      intro t ht1 ht2
      have hpt : p (t • x) = f (π1 t) * p x := p.map_smul t x
      rw [ht1, zero_mul] at hpt
      have hmem : t • x ∈ LinearMap.ker p := LinearMap.mem_ker.mpr hpt
      rw [← hex] at hmem
      obtain ⟨n, hn⟩ := hmem
      have h5 := hi5 n
      rw [he1c, map_zero, zero_mul, map_zero, hn, ← mul_smul, he1mul t ht2] at h5
      exact h5.symm
    obtain ⟨y, hy⟩ : ∃ y : E, y = e1 • x := ⟨_, rfl⟩
    have hpy : p y = 1 := by
      have h7 : p (e1 • x) = f (π1 e1) * p x := p.map_smul e1 x
      rw [he1a, map_one, hx, mul_one] at h7
      rw [hy]
      exact h7
    have hry : ∀ r : A, r • y = algebraMap ℚ A (f (π1 r)) • y := by
      intro r
      have ht := key ((r - algebraMap ℚ A (f (π1 r))) * e1)
        (by rw [map_mul, he1a, mul_one, map_sub, map_sub, hχalg, sub_self])
        (by rw [map_mul, he1c, mul_zero])
      rw [mul_smul, sub_smul, sub_eq_zero, ← hy] at ht
      exact ht
    refine hns ⟨{ toFun := fun c => algebraMap ℚ A c • y, map_add' := ?_, map_smul' := ?_ }, ?_⟩
    · intro a b
      show algebraMap ℚ A (a + b) • y = algebraMap ℚ A a • y + algebraMap ℚ A b • y
      rw [map_add, add_smul]
    · intro r c
      show algebraMap ℚ A (f (π1 r) * c) • y = r • (algebraMap ℚ A c • y)
      rw [← mul_smul, ← Algebra.commutes, mul_smul, hry r, ← mul_smul, ← map_mul, mul_comm]
    · apply LinearMap.ext
      intro c
      show p (algebraMap ℚ A c • y) = c
      have h6 : p (algebraMap ℚ A c • y) = f (π1 (algebraMap ℚ A c)) * p y := p.map_smul _ y
      rw [h6, hχalg, hpy, mul_one]
  have htow : ∀ π : A →+* TrivSqZeroExt ℚ ℚ,
      let _ : Module A ℚ := Module.compHom ℚ (f.comp π)
      IsScalarTower ℚ A ℚ := by
    intro π _
    exact ⟨fun k a x => by
      show f (π (k • a)) * x = k * (f (π a) * x)
      rw [map_rat_smul, map_rat_smul, smul_eq_mul, mul_assoc]⟩
  obtain ⟨u1, hu1, -, -⟩ := hmk (TrivSqZeroExt.inr 1) 0 0
  obtain ⟨u2, -, -, hu2⟩ := hmk 0 0 (TrivSqZeroExt.inr 1)
  exact hsplit (@h ℚ _ A _ _ hfinA hconn
    ℚ _ (Module.compHom ℚ (f.comp π1)) _ (htow π1) _
    ℚ _ (Module.compHom ℚ (f.comp π2)) _ (htow π2) _
    (hind _) (hind _) (hself π1 ⟨u1, hu1⟩) (hself π2 ⟨u2, hu2⟩))
