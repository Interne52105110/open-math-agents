import OMAStatements.S_mo_142275
import Mathlib

/-!
The Segre map `([x], [y]) ↦ [x ⊗ y]` (coordinates `x a * y b`) is injective, its chart domains
are the products of chart domains, and in affine charts it is the polynomial map
`(u, v) ↦ (ũ a * ṽ b)` (with `ũ`, `ṽ` the dehomogenised vectors), which has the smooth
left inverse reading off the coordinates `(a, j)` and `(i, b)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_142275.main := by
  have key : ∀ (K : Type) [NontriviallyNormedField K] (n m : ℕ),
      OMA.S_mo_142275.HasSegreBound K n m := by
    intro K _ n m
    have hcd' : ∀ {A : Type} (i : A) (w : A → K) (hw : w ≠ 0),
        OMA.S_mo_142275.chartDomain i (Projectivization.mk K w hw) ↔ w i ≠ 0 :=
      fun _ _ _ => Iff.rfl
    have hco' : ∀ {A : Type} (i : A) (w : A → K) (hw : w ≠ 0),
        OMA.S_mo_142275.coord i (Projectivization.mk K w hw) = fun a => w a.val / w i :=
      fun _ _ _ => rfl
    have hcd : ∀ {A : Type} (i : A) (P : Projectivization K (A → K)),
        OMA.S_mo_142275.chartDomain i P ↔ P.rep i ≠ 0 := by
      intro A i P
      conv_lhs => rw [← P.mk_rep]
      exact hcd' i _ _
    have hco : ∀ {A : Type} (i : A) (P : Projectivization K (A → K)),
        OMA.S_mo_142275.coord i P = fun a => P.rep a.val / P.rep i := by
      intro A i P
      conv_lhs => rw [← P.mk_rep]
      exact hco' i _ _
    have hne : ∀ p : OMA.S_mo_142275.Proj K (Fin (n+1)) × OMA.S_mo_142275.Proj K (Fin (m+1)),
        (fun ab : Fin (n+1) × Fin (m+1) => p.1.rep ab.1 * p.2.rep ab.2) ≠ 0 := by
      intro p
      obtain ⟨a₀, ha⟩ := Function.ne_iff.1 p.1.rep_nonzero
      obtain ⟨b₀, hb⟩ := Function.ne_iff.1 p.2.rep_nonzero
      exact fun h => mul_ne_zero ha hb (congrFun h (a₀, b₀))
    unfold OMA.S_mo_142275.HasSegreBound
    dsimp only
    refine ⟨fun p => Projectivization.mk K
      (fun ab : Fin (n+1) × Fin (m+1) => p.1.rep ab.1 * p.2.rep ab.2) (hne p), ?_, ?_⟩
    · intro p p' h
      obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).1 h
      have e : ∀ a b, t * (p'.1.rep a * p'.2.rep b) = p.1.rep a * p.2.rep b :=
        fun a b => congrFun ht (a, b)
      obtain ⟨a₀, ha⟩ := Function.ne_iff.1 p.1.rep_nonzero
      obtain ⟨b₀, hb⟩ := Function.ne_iff.1 p.2.rep_nonzero
      have ha' : p.1.rep a₀ ≠ 0 := ha
      have hb' : p.2.rep b₀ ≠ 0 := hb
      have h1 : p.1 = p'.1 := by
        rw [← p.1.mk_rep, ← p'.1.mk_rep, Projectivization.mk_eq_mk_iff']
        refine ⟨t * p'.2.rep b₀ / p.2.rep b₀, funext fun a => ?_⟩
        show t * p'.2.rep b₀ / p.2.rep b₀ * p'.1.rep a = p.1.rep a
        rw [div_mul_eq_mul_div, div_eq_iff hb']
        linear_combination e a b₀
      have h2 : p.2 = p'.2 := by
        rw [← p.2.mk_rep, ← p'.2.mk_rep, Projectivization.mk_eq_mk_iff']
        refine ⟨t * p'.1.rep a₀ / p.1.rep a₀, funext fun b => ?_⟩
        show t * p'.1.rep a₀ / p.1.rep a₀ * p'.2.rep b = p.2.rep b
        rw [div_mul_eq_mul_div, div_eq_iff ha']
        linear_combination e a₀ b
      exact Prod.ext h1 h2
    · intro i j
      refine ⟨fun q ab => (if h : ab.val.1 = i then (1 : K) else q.1 ⟨ab.val.1, h⟩) *
          (if h : ab.val.2 = j then (1 : K) else q.2 ⟨ab.val.2, h⟩),
        fun w => (fun a => w ⟨(a.val, j), fun h => a.property (congrArg Prod.fst h)⟩,
          fun b => w ⟨(i, b.val), fun h => b.property (congrArg Prod.snd h)⟩),
        ?_, ?_, ?_, ?_⟩
      · refine contDiff_pi.2 fun ab => ContDiff.mul ?_ ?_
        · by_cases h : ab.val.1 = i
          · simp only [dif_pos h]
            exact contDiff_const
          · simp only [dif_neg h]
            exact (contDiff_apply K K (⟨ab.val.1, h⟩ : {a : Fin (n+1) // a ≠ i})).comp
              contDiff_fst
        · by_cases h : ab.val.2 = j
          · simp only [dif_pos h]
            exact contDiff_const
          · simp only [dif_neg h]
            exact (contDiff_apply K K (⟨ab.val.2, h⟩ : {b : Fin (m+1) // b ≠ j})).comp
              contDiff_snd
      · exact ContDiff.prodMk (contDiff_pi.2 fun _ => contDiff_apply K K _)
          (contDiff_pi.2 fun _ => contDiff_apply K K _)
      · intro q
        refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
        · show (if h : a.val = i then (1 : K) else q.1 ⟨a.val, h⟩) *
              (if h : j = j then (1 : K) else q.2 ⟨j, h⟩) = q.1 a
          rw [dif_neg a.property, dif_pos rfl, mul_one]
        · show (if h : i = i then (1 : K) else q.1 ⟨i, h⟩) *
              (if h : b.val = j then (1 : K) else q.2 ⟨b.val, h⟩) = q.2 b
          rw [dif_pos rfl, dif_neg b.property, one_mul]
      · intro p
        have e1 := hcd i p.1
        have e2 := hcd j p.2
        refine ⟨?_, fun h1 h2 => ?_⟩
        · rw [e1, e2, ← mul_ne_zero_iff]
          exact hcd' (i, j) _ _
        · rw [e1] at h1
          rw [e2] at h2
          refine (hco' (i, j) _ _).trans ?_
          rw [hco i p.1, hco j p.2]
          ext ⟨⟨a, b⟩, hab⟩
          by_cases ha : a = i
          · by_cases hb : b = j
            · exact absurd (Prod.ext ha hb) hab
            · simp only [dif_pos ha, dif_neg hb]
              rw [ha, one_mul, mul_div_mul_left _ _ h1]
          · by_cases hb : b = j
            · simp only [dif_neg ha, dif_pos hb]
              rw [hb, mul_one, mul_div_mul_right _ _ h2]
            · simp only [dif_neg ha, dif_neg hb]
              rw [div_mul_div_comm]
  exact fun n m => ⟨key ℝ n m, key ℂ n m⟩
