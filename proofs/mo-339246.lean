import OMAStatements.S_mo_339246
import Mathlib

/-!
Integrate the pointwise time derivative first and use Fubini.
The spatial flux has zero boundary values. Writing the potential as
a power of the square handles zeros of the solution as well.
-/

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_339246.main := by
  intro T L p u v w z r hT hL hp hu hv hw hz hr du _dw dz dr dv bd eqn J I
  have hp0 : p + 1 ≠ 0 := by linarith
  let R := Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) L
  have space {f : ℝ → ℝ → ℝ} (hf : ContinuousOn f.uncurry R)
      {t : ℝ} (ht : t ∈ Icc 0 T) : IntervalIntegrable (f t) volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hL.le]
    exact hf.comp (f := fun x => (t,x)) (continuousOn_const.prodMk continuousOn_id)
      (fun _ hx => ⟨ht,hx⟩)
  have ft (f g : ℝ → ℝ → ℝ) (hf : ContinuousOn f.uncurry R)
      (hg : ContinuousOn g.uncurry R)
      (d : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, HasDerivAt (fun s => f s x) (g t x) t) :
      ContinuousOn (fun t => ∫ x in (0 : ℝ)..L, f t x) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, (∫ x in (0 : ℝ)..L, f t x) - (∫ x in (0 : ℝ)..L, f 0 x) =
        ∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..L, g s x := by
    have hi : IntegrableOn g.uncurry R :=
      hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have he (t : ℝ) (ht : t ∈ Icc 0 T) :
        (∫ x in (0 : ℝ)..L, f t x) - (∫ x in (0 : ℝ)..L, f 0 x) =
        ∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..L, g s x := by
      have sub : uIcc 0 t ⊆ Icc 0 T := by
        rw [uIcc_of_le ht.1]
        exact Icc_subset_Icc_right ht.2
      have hi' : IntegrableOn g.uncurry (uIoc 0 t ×ˢ uIoc 0 L) := by
        apply hi.mono_set
        rw [uIoc_of_le ht.1, uIoc_of_le hL.le]
        exact fun _ h => ⟨⟨h.1.1.le,h.1.2.trans ht.2⟩,h.2.1.le,h.2.2⟩
      rw [intervalIntegral_intervalIntegral_swap hi',
        ← intervalIntegral.integral_sub (space hf ht) (space hf (left_mem_Icc.mpr hT.le))]
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hL.le] at hx
      symm
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => f s x)
      · exact fun s hs => d s (sub hs) x hx
      · apply ContinuousOn.intervalIntegrable
        exact hg.comp (f := fun s => (s,x)) (continuousOn_id.prodMk continuousOn_const)
          (fun _ hs => ⟨sub hs,hx⟩)
    refine ⟨?_, he⟩
    have hi' : IntegrableOn (fun s => ∫ x in (0 : ℝ)..L, g s x) (uIcc 0 T) := by
      simp_rw [uIcc_of_le hT.le, intervalIntegral.integral_of_le hL.le]
      have hprod : Integrable g.uncurry
          ((volume.restrict (Icc 0 T)).prod (volume.restrict (Ioc 0 L))) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact hi.mono_set (fun _ h => ⟨h.1,h.2.1.le,h.2.2⟩)
      exact hprod.integral_prod_left
    have hc := intervalIntegral.continuousOn_primitive_interval hi'
    rw [uIcc_of_le hT.le] at hc
    exact (hc.add (continuousOn_const (c := ∫ x in (0 : ℝ)..L, f 0 x))).congr
      (fun t ht => (sub_eq_iff_eq_add.mp (he t ht)))
  let B := fun t x => |u t x| ^ (p + 1)
  let A := fun t x => w t x ^ 2
  let b := fun t x => v t x * (p + 1) * u t x * |u t x| ^ (p - 1)
  have cB : ContinuousOn B.uncurry R := hu.abs.rpow_const (fun _ _ => Or.inr (by linarith))
  have cA : ContinuousOn A.uncurry R := hw.pow 2
  have cb : ContinuousOn b.uncurry R :=
    ((hv.mul continuousOn_const).mul hu).mul
      (hu.abs.rpow_const (fun _ _ => Or.inr (by linarith)))
  have db (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) (hx : x ∈ Icc 0 L) :
      HasDerivAt (fun s => B s x) (b t x) t := by
    have pw (a q : ℝ) : (a ^ 2) ^ q = |a| ^ (2 * q) := by
      rw [← sq_abs a, ← Real.rpow_natCast_mul (abs_nonneg a)]
      norm_num
    have h := ((du t ht x hx).fun_pow 2).rpow_const (p := (p+1)/2) (Or.inr (by linarith))
    simp only [pw, show 2 * ((p+1)/2) = p+1 by ring,
      show 2 * ((p+1)/2 - 1) = p-1 by ring] at h
    have hb : b t x = ((2 : ℕ) * u t x ^ (2 - 1 : ℕ) * v t x) * ((p+1)/2) *
        |u t x| ^ (p-1) := by
      unfold b
      rw [show (2 - 1 : ℕ) = 1 by rfl, pow_one, Nat.cast_ofNat]
      ring
    rw [hb]
    exact h
  let F := fun t x => (1/2 : ℝ) * A t x - (1/(p+1)) * B t x
  let D := fun t x => w t x * r t x - (1/(p+1)) * b t x
  have cF : ContinuousOn F.uncurry R := (continuousOn_const.mul cA).sub (continuousOn_const.mul cB)
  have cD : ContinuousOn D.uncurry R := (hw.mul hr).sub (continuousOn_const.mul cb)
  have dF (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) (hx : x ∈ Icc 0 L) :
      HasDerivAt (fun s => F s x) (D t x) t := by
    have hd : D t x = (1/2 : ℝ) * ((2 : ℕ) * w t x ^ (2 - 1 : ℕ) * r t x) -
        (1/(p+1)) * b t x := by
      unfold D
      norm_num
      ring
    rw [hd]
    exact (((dr t ht x hx).pow 2).const_mul (1/2 : ℝ)).sub
      ((db t ht x hx).const_mul (1/(p+1)))
  have j (t : ℝ) (ht : t ∈ Icc 0 T) : J t = ∫ x in (0 : ℝ)..L, F t x := by
    unfold F
    rw [intervalIntegral.integral_sub ((space cA ht).const_mul _) ((space cB ht).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have iden (t : ℝ) (_ht : t ∈ Icc 0 T) :
      I t = 2 * J t - ((p-1)/(p+1)) * (∫ x in (0 : ℝ)..L, B t x) := by
    unfold I J B
    field_simp
    ring
  obtain ⟨cj, ej⟩ := ft F D cF cD dF
  have cJ : ContinuousOn J (Icc 0 T) := cj.congr j
  refine ⟨iden, ?_, cJ, ?_⟩
  · intro t ht
    have e := ej t ht
    rw [← j t ht, ← j 0 (left_mem_Icc.mpr hT.le)] at e
    have en : (∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..L, D s x) =
        -(∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..L, v s x ^ 2) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      have h : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have cv : ContinuousOn (fun a : ℝ × ℝ => v a.1 a.2 ^ 2) R := hv.pow 2
      have iv : IntervalIntegrable (fun x => v s x ^ 2) volume 0 L :=
        space (f := fun a x => v a x ^ 2) cv h
      change (∫ x in (0 : ℝ)..L, D s x) = -(∫ x in (0 : ℝ)..L, v s x ^ 2)
      rw [← add_eq_zero_iff_eq_neg, ← intervalIntegral.integral_add (space cD h) iv]
      have flux (x : ℝ) (hx : x ∈ uIcc 0 L) :
          HasDerivAt (fun y => w s y * v s y) (D s x + v s x ^ 2) x := by
        rw [uIcc_of_le hL.le] at hx
        have hh := eqn s h x hx
        have he : D s x + v s x ^ 2 = z s x * v s x + w s x * r s x := by
          unfold D b
          have hb : 1 / (p + 1) * (v s x * (p + 1) * u s x * |u s x| ^ (p - 1)) =
              v s x * (u s x * |u s x| ^ (p - 1)) := by
            field_simp
          rw [hb, ← hh]
          ring
        rw [he]
        exact (dz s h x hx).mul (dv s h x hx)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt flux ((space cD h).add iv),
        (bd s h).1, (bd s h).2, mul_zero, mul_zero, sub_self]
    linarith
  · exact ((continuousOn_const.mul cJ).sub
      (continuousOn_const.mul (ft B b cB cb db).1)).congr iden
