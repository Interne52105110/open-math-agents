import OMAStatements.S_mo_310427
import Mathlib

/-!
Use reflection invariance and parity of consecutive products. Bound small anticanonical degrees by sums of squares and test exceptional classes.
-/

open OMA.S_mo_310427 in
theorem OMA.solution : type_of% @OMA.S_mo_310427.main := by
  have sm (k) (f : Fin k → ℤ) : isum k f = ∑ i, f i := by
    induction k with
    | zero => simp [isum]
    | succ k ih => rw [isum, ih, Fin.sum_univ_castSucc]; rfl
  have bil {k} (D E F : PicDiv k) (t : ℤ) :
      inter D (picAdd E (picSmul t F)) = inter D E + t * inter D F := by
    simp only [inter,sm,picAdd,picSmul,mul_add,Finset.sum_add_distrib]
    simp_rw [mul_left_comm (D.mult _) t, ← Finset.mul_sum]
    ring
  have comm {k} (D E : PicDiv k) : inter D E = inter E D := by
    simp only [inter,mul_comm]
  have aa (k) : inter (antiCanonK k) (antiCanonK k) = 9-(k:ℤ) := by
    simp [inter,sm,antiCanonK]
  have neg {k} (D : PicDiv k) : inter D (canonK k) = -inter D (antiCanonK k) := by
    simp [inter,sm,canonK,antiCanonK]
    ring
  have rr {k} (D : PicDiv k) :
      2 * chiRR D = 2 + inter D D + inter D (antiCanonK k) := by
    have ev (z : ℤ) : 2 ∣ z*z+z := by
      rcases Int.even_or_odd z with ⟨a,h⟩|⟨a,h⟩
      · rw [h]; exact ⟨2*a*a+a,by ring⟩
      · rw [h]; exact ⟨2*a*a+3*a+1,by ring⟩
    have h : inter D (picAdd D (antiCanonK k)) = inter D D + inter D (antiCanonK k) := by
      simp [inter,sm,picAdd,antiCanonK,mul_add,Finset.sum_add_distrib]
      ring
    have l : 2 ∣ inter D D + inter D (antiCanonK k) := by
      have a : 2 ∣ D.deg*D.deg+D.deg*3 := by have := ev D.deg; omega
      have b : 2 ∣ ∑ i, (D.mult i*D.mult i + D.mult i) :=
        Finset.dvd_sum (fun i _ => ev _)
      rw [Finset.sum_add_distrib] at b
      simp only [inter,sm,antiCanonK,mul_one]
      omega
    unfold chiRR
    rw [h]
    omega
  have amp (k) (h : k ≤ 8) : IsNumericallyAmpleDP k (antiCanonK k) := by
    refine ⟨by change (0:ℤ) < 3; decide,by rw [aa]; omega,?_⟩
    intro E he
    rw [comm]
    have := he.2
    rw [neg] at this
    omega
  have ac (k) : chiRR (antiCanonK k) = 10-(k:ℤ) := by
    have := rr (antiCanonK k)
    rw [aa] at this
    omega
  have pe {k} (D : PicDiv k) (c : ℤ) :
      inter D (picSmul c (antiCanonK k)) = c * inter D (antiCanonK k) := by
    simp [inter,picSmul,sm,antiCanonK,mul_comm _ c,← Finset.mul_sum]
    ring
  have hod {k} (hk : k ≤ 8) (D : PicDiv k) (hd : IsNumericallyAmpleDP k D) :
      1 ≤ inter D (antiCanonK k) ∧
      (9-(k:ℤ))*inter D D ≤ inter D (antiCanonK k)^2 ∧
      (∀ c : ℤ, inter D (antiCanonK k) = (9-(k:ℤ))*c →
        inter D D = (9-(k:ℤ))*c^2 → D = picSmul c (antiCanonK k)) := by
    let s := 9-(k:ℤ)
    let t := inter D (antiCanonK k)
    let f := fun i => (3*D.mult i-D.deg)^2
    have e : (∑ i, f i) + s*D.deg^2 + 9*inter D D = 6*D.deg*t := by
      have u (i) : f i = 9*(D.mult i*D.mult i) - 6*D.deg*D.mult i + D.deg^2 := by unfold f; ring
      simp only [u,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
        Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,s,t,inter,sm,antiCanonK,mul_one]
      ring
    have l (i) : 0 ≤ f i := sq_nonneg _
    have n := Finset.sum_nonneg (s := Finset.univ) (fun i _ => l i)
    have ps : 0 < s := by unfold s; omega
    have pd := hd.1
    have pq := hd.2.1
    have pt : 0 < t := by
      by_contra! h
      nlinarith [mul_nonpos_of_nonneg_of_nonpos pd.le h,mul_nonneg ps.le (sq_nonneg D.deg)]
    have idn : s * (∑ i, f i) + (s*D.deg - 3*t)^2 = 9*(t^2-s*inter D D) := by
      linear_combination s*e
    refine ⟨pt,?_,?_⟩
    · change s * inter D D ≤ t^2
      nlinarith [mul_nonneg ps.le n,sq_nonneg (s*D.deg-3*t)]
    · intro c h1 h2
      change t = s*c at h1
      change inter D D = s*c^2 at h2
      rw [h1,h2] at idn
      have z : (∑ i, f i) = 0 := by
        by_contra h
        nlinarith [mul_pos ps (lt_of_le_of_ne n (Ne.symm h)),sq_nonneg (s*D.deg-3*(s*c))]
      rw [z] at idn
      have d : D.deg = 3*c := by
        apply mul_left_cancel₀ ps.ne'
        nlinarith [sq_eq_zero_iff.mp (show (s*D.deg-3*(s*c))^2 = 0 by linarith)]
      have m : D.mult = fun _ => c := by
        funext i
        have u := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => l j)).mp z i (Finset.mem_univ _)
        have := sq_eq_zero_iff.mp (show (3*D.mult i-D.deg)^2 = 0 from u)
        omega
      cases D
      exact congrArg₂ PicDiv.mk (d.trans (mul_comm 3 c)) (by simpa [picSmul,antiCanonK] using m : _ = (picSmul c (antiCanonK k)).mult)
  refine ⟨?_,?_,fun k _ h => ⟨amp k h,ac k⟩,?_,?_,⟨by decide,ac 7⟩,?_,?_,?_,?_⟩
  · intro k D
    constructor
    · simp [inter,canonK,sm]
    rw [rr]
    simp [inter,sm,antiCanonK,add_mul,Finset.sum_add_distrib]
    ring
  · intro k a b c ab ac' bc
    have iv (D : PicDiv k) : cremona a b c (cremona a b c D) = D := by
      cases D with
      | mk d m =>
        simp only [cremona,PicDiv.mk.injEq]
        constructor
        · simp; ring
        funext i
        simp only [true_or,or_true,ite_true]
        split <;> ring
    have iso (D F : PicDiv k) : inter (cremona a b c D) (cremona a b c F) = inter D F := by
      let x := D.deg - D.mult a - D.mult b - D.mult c
      let y := F.deg - F.mult a - F.mult b - F.mult c
      let r := fun i => D.mult i*y + F.mult i*x + x*y
      have eq (i) : (cremona a b c D).mult i * (cremona a b c F).mult i =
          D.mult i * F.mult i + (if i=a then r a else 0) +
            (if i=b then r b else 0) + (if i=c then r c else 0) := by
        by_cases ha : i=a
        · subst i; simp [cremona,ab,ac',r,x,y]; ring
        by_cases hb : i=b
        · subst i; simp [cremona,ha,bc,r,x,y]; ring
        by_cases hc : i=c
        · subst i; simp [cremona,ha,hb,r,x,y]; ring
        simp [ha,hb,hc,cremona]
      unfold inter
      rw [sm,sm]
      simp_rw [eq,Finset.sum_add_distrib]
      simp [r,x,y,cremona]
      ring
    have fix : cremona a b c (canonK k) = canonK k := by
      simp [cremona,canonK]
    have ck (D : PicDiv k) : inter (cremona a b c D) (canonK k) = inter D (canonK k) := by
      simpa only [fix] using iso D (canonK k)
    refine ⟨iv,iso,fix,fun E => by simp only [IsMinusOneClass,iso,ck],
      fun E => by simp only [IsRootClass,iso,ck],?_⟩
    intro D
    have e := ck D
    rw [neg,neg] at e
    have t := rr (cremona a b c D)
    rw [iso] at t
    have := rr D
    omega
  · intro k hk hl D hd
    obtain ⟨p,h,_⟩ := hod (by omega) D hd
    have q := hd.2.1
    have r := rr D
    have d := hd.1
    have a : 3 ≤ inter D (antiCanonK k) := by
      by_contra! e
      have u : inter D (antiCanonK k) = 1 ∨ inter D (antiCanonK k) = 2 := by omega
      rcases u with u|u <;> rw [u] at h r
      · nlinarith
      · have : 2 ≤ inter D D := by omega
        nlinarith
    refine ⟨a,?_⟩
    by_contra! e
    have ht : inter D (antiCanonK k) = 3 := by omega
    have hq : inter D D = 1 := by omega
    clear h p r a q e
    interval_cases k
    · change D.deg*3 - (0 + D.mult 0*1) = 3 at ht
      change D.deg*D.deg - (0 + D.mult 0*D.mult 0) = 1 at hq
      have u0 := hd.2.2 ⟨0,![-1]⟩ (by unfold IsMinusOneClass; decide)
      change 1 ≤ D.deg*0 - (0 + D.mult 0*(-1)) at u0
      have : D.deg > D.mult 0 := by nlinarith
      omega
    · change D.deg*3 - (0 + D.mult 0*1 + D.mult 1*1) = 3 at ht
      change D.deg*D.deg - (0 + D.mult 0*D.mult 0 + D.mult 1*D.mult 1) = 1 at hq
      have u0 := hd.2.2 ⟨1,![1,1]⟩ (by unfold IsMinusOneClass; decide)
      change 1 ≤ D.deg*1 - (0 + D.mult 0*(1) + D.mult 1*(1)) at u0
      have u1 := hd.2.2 ⟨1,![1,1]⟩ (by unfold IsMinusOneClass; decide)
      change 1 ≤ D.deg*1 - (0 + D.mult 0*(1) + D.mult 1*(1)) at u1
      have v := hd.2.2 ⟨0,![-1,0]⟩ (by unfold IsMinusOneClass; decide)
      change 1 ≤ D.deg*0 - (0 + D.mult 0*(-1) + D.mult 1*(0)) at v
      have g : 1 < D.deg := by
        have l := hd.2.2 ⟨0,![0,-1]⟩ (by unfold IsMinusOneClass; decide)
        change 1 ≤ D.deg*0 - (0 + D.mult 0*(0) + D.mult 1*(-1)) at l
        omega
      linarith
    · change D.deg*3 - (0 + D.mult 0*1 + D.mult 1*1 + D.mult 2*1) = 3 at ht
      change D.deg*D.deg - (0 + D.mult 0*D.mult 0 + D.mult 1*D.mult 1 + D.mult 2*D.mult 2) = 1 at hq
      have u0 := hd.2.2 ⟨1,![1,1,0]⟩ (by unfold IsMinusOneClass; decide)
      change 1 ≤ D.deg*1 - (0 + D.mult 0*(1) + D.mult 1*(1) + D.mult 2*(0)) at u0
      have u1 := hd.2.2 ⟨1,![0,1,1]⟩ (by unfold IsMinusOneClass; decide)
      change 1 ≤ D.deg*1 - (0 + D.mult 0*(0) + D.mult 1*(1) + D.mult 2*(1)) at u1
      have u2 := hd.2.2 ⟨1,![1,0,1]⟩ (by unfold IsMinusOneClass; decide)
      change 1 ≤ D.deg*1 - (0 + D.mult 0*(1) + D.mult 1*(0) + D.mult 2*(1)) at u2
      have v := hd.2.2 ⟨0,![-1,0,0]⟩ (by unfold IsMinusOneClass; decide)
      change 1 ≤ D.deg*0 - (0 + D.mult 0*(-1) + D.mult 1*(0) + D.mult 2*(0)) at v
      have g : 1 < D.deg := by
        have l := hd.2.2 ⟨0,![0,-1,0]⟩ (by unfold IsMinusOneClass; decide)
        change 1 ≤ D.deg*0 - (0 + D.mult 0*(0) + D.mult 1*(-1) + D.mult 2*(0)) at l
        omega
      linarith
    · change D.deg*3 - (0 + D.mult 0*1 + D.mult 1*1 + D.mult 2*1 + D.mult 3*1) = 3 at ht
      change D.deg*D.deg - (0 + D.mult 0*D.mult 0 + D.mult 1*D.mult 1 + D.mult 2*D.mult 2 + D.mult 3*D.mult 3) = 1 at hq
      have u0 := hd.2.2 ⟨1,![1,1,0,0]⟩ (by unfold IsMinusOneClass; decide)
      change 1 ≤ D.deg*1 - (0 + D.mult 0*(1) + D.mult 1*(1) + D.mult 2*(0) + D.mult 3*(0)) at u0
      have u1 := hd.2.2 ⟨1,![0,1,1,0]⟩ (by unfold IsMinusOneClass; decide)
      change 1 ≤ D.deg*1 - (0 + D.mult 0*(0) + D.mult 1*(1) + D.mult 2*(1) + D.mult 3*(0)) at u1
      have u2 := hd.2.2 ⟨1,![0,0,1,1]⟩ (by unfold IsMinusOneClass; decide)
      change 1 ≤ D.deg*1 - (0 + D.mult 0*(0) + D.mult 1*(0) + D.mult 2*(1) + D.mult 3*(1)) at u2
      have u3 := hd.2.2 ⟨1,![1,0,0,1]⟩ (by unfold IsMinusOneClass; decide)
      change 1 ≤ D.deg*1 - (0 + D.mult 0*(1) + D.mult 1*(0) + D.mult 2*(0) + D.mult 3*(1)) at u3
      have v := hd.2.2 ⟨0,![-1,0,0,0]⟩ (by unfold IsMinusOneClass; decide)
      change 1 ≤ D.deg*0 - (0 + D.mult 0*(-1) + D.mult 1*(0) + D.mult 2*(0) + D.mult 3*(0)) at v
      have g : 1 < D.deg := by
        have l := hd.2.2 ⟨0,![0,-1,0,0]⟩ (by unfold IsMinusOneClass; decide)
        change 1 ≤ D.deg*0 - (0 + D.mult 0*(0) + D.mult 1*(-1) + D.mult 2*(0) + D.mult 3*(0)) at l
        omega
      linarith
    · change D.deg*3 - (0 + D.mult 0*1 + D.mult 1*1 + D.mult 2*1 + D.mult 3*1 + D.mult 4*1) = 3 at ht
      change D.deg*D.deg - (0 + D.mult 0*D.mult 0 + D.mult 1*D.mult 1 + D.mult 2*D.mult 2 + D.mult 3*D.mult 3 + D.mult 4*D.mult 4) = 1 at hq
      have u0 := hd.2.2 ⟨1,![1,1,0,0,0]⟩ (by unfold IsMinusOneClass; decide)
      change 1 ≤ D.deg*1 - (0 + D.mult 0*(1) + D.mult 1*(1) + D.mult 2*(0) + D.mult 3*(0) + D.mult 4*(0)) at u0
      have u1 := hd.2.2 ⟨1,![0,1,1,0,0]⟩ (by unfold IsMinusOneClass; decide)
      change 1 ≤ D.deg*1 - (0 + D.mult 0*(0) + D.mult 1*(1) + D.mult 2*(1) + D.mult 3*(0) + D.mult 4*(0)) at u1
      have u2 := hd.2.2 ⟨1,![0,0,1,1,0]⟩ (by unfold IsMinusOneClass; decide)
      change 1 ≤ D.deg*1 - (0 + D.mult 0*(0) + D.mult 1*(0) + D.mult 2*(1) + D.mult 3*(1) + D.mult 4*(0)) at u2
      have u3 := hd.2.2 ⟨1,![0,0,0,1,1]⟩ (by unfold IsMinusOneClass; decide)
      change 1 ≤ D.deg*1 - (0 + D.mult 0*(0) + D.mult 1*(0) + D.mult 2*(0) + D.mult 3*(1) + D.mult 4*(1)) at u3
      have u4 := hd.2.2 ⟨1,![1,0,0,0,1]⟩ (by unfold IsMinusOneClass; decide)
      change 1 ≤ D.deg*1 - (0 + D.mult 0*(1) + D.mult 1*(0) + D.mult 2*(0) + D.mult 3*(0) + D.mult 4*(1)) at u4
      have v := hd.2.2 ⟨0,![-1,0,0,0,0]⟩ (by unfold IsMinusOneClass; decide)
      change 1 ≤ D.deg*0 - (0 + D.mult 0*(-1) + D.mult 1*(0) + D.mult 2*(0) + D.mult 3*(0) + D.mult 4*(0)) at v
      have g : 1 < D.deg := by
        have l := hd.2.2 ⟨0,![0,-1,0,0,0]⟩ (by unfold IsMinusOneClass; decide)
        change 1 ≤ D.deg*0 - (0 + D.mult 0*(0) + D.mult 1*(-1) + D.mult 2*(0) + D.mult 3*(0) + D.mult 4*(0)) at l
        omega
      linarith
    · change D.deg*3 - (0 + D.mult 0*1 + D.mult 1*1 + D.mult 2*1 + D.mult 3*1 + D.mult 4*1 + D.mult 5*1) = 3 at ht
      change D.deg*D.deg - (0 + D.mult 0*D.mult 0 + D.mult 1*D.mult 1 + D.mult 2*D.mult 2 + D.mult 3*D.mult 3 + D.mult 4*D.mult 4 + D.mult 5*D.mult 5) = 1 at hq
      have u0 := hd.2.2 ⟨2,![0,1,1,1,1,1]⟩ (by unfold IsMinusOneClass; decide)
      change 1 ≤ D.deg*2 - (0 + D.mult 0*(0) + D.mult 1*(1) + D.mult 2*(1) + D.mult 3*(1) + D.mult 4*(1) + D.mult 5*(1)) at u0
      have u1 := hd.2.2 ⟨2,![1,0,1,1,1,1]⟩ (by unfold IsMinusOneClass; decide)
      change 1 ≤ D.deg*2 - (0 + D.mult 0*(1) + D.mult 1*(0) + D.mult 2*(1) + D.mult 3*(1) + D.mult 4*(1) + D.mult 5*(1)) at u1
      have u2 := hd.2.2 ⟨2,![1,1,0,1,1,1]⟩ (by unfold IsMinusOneClass; decide)
      change 1 ≤ D.deg*2 - (0 + D.mult 0*(1) + D.mult 1*(1) + D.mult 2*(0) + D.mult 3*(1) + D.mult 4*(1) + D.mult 5*(1)) at u2
      have u3 := hd.2.2 ⟨2,![1,1,1,0,1,1]⟩ (by unfold IsMinusOneClass; decide)
      change 1 ≤ D.deg*2 - (0 + D.mult 0*(1) + D.mult 1*(1) + D.mult 2*(1) + D.mult 3*(0) + D.mult 4*(1) + D.mult 5*(1)) at u3
      have u4 := hd.2.2 ⟨2,![1,1,1,1,0,1]⟩ (by unfold IsMinusOneClass; decide)
      change 1 ≤ D.deg*2 - (0 + D.mult 0*(1) + D.mult 1*(1) + D.mult 2*(1) + D.mult 3*(1) + D.mult 4*(0) + D.mult 5*(1)) at u4
      have u5 := hd.2.2 ⟨2,![1,1,1,1,1,0]⟩ (by unfold IsMinusOneClass; decide)
      change 1 ≤ D.deg*2 - (0 + D.mult 0*(1) + D.mult 1*(1) + D.mult 2*(1) + D.mult 3*(1) + D.mult 4*(1) + D.mult 5*(0)) at u5
      have v0 := hd.2.2 ⟨0,![-1,0,0,0,0,0]⟩ (by unfold IsMinusOneClass; decide)
      change 1 ≤ D.deg*0 - (0 + D.mult 0*(-1) + D.mult 1*(0) + D.mult 2*(0) + D.mult 3*(0) + D.mult 4*(0) + D.mult 5*(0)) at v0
      have v1 := hd.2.2 ⟨0,![0,-1,0,0,0,0]⟩ (by unfold IsMinusOneClass; decide)
      change 1 ≤ D.deg*0 - (0 + D.mult 0*(0) + D.mult 1*(-1) + D.mult 2*(0) + D.mult 3*(0) + D.mult 4*(0) + D.mult 5*(0)) at v1
      have v2 := hd.2.2 ⟨0,![0,0,-1,0,0,0]⟩ (by unfold IsMinusOneClass; decide)
      change 1 ≤ D.deg*0 - (0 + D.mult 0*(0) + D.mult 1*(0) + D.mult 2*(-1) + D.mult 3*(0) + D.mult 4*(0) + D.mult 5*(0)) at v2
      have v3 := hd.2.2 ⟨0,![0,0,0,-1,0,0]⟩ (by unfold IsMinusOneClass; decide)
      change 1 ≤ D.deg*0 - (0 + D.mult 0*(0) + D.mult 1*(0) + D.mult 2*(0) + D.mult 3*(-1) + D.mult 4*(0) + D.mult 5*(0)) at v3
      have v4 := hd.2.2 ⟨0,![0,0,0,0,-1,0]⟩ (by unfold IsMinusOneClass; decide)
      change 1 ≤ D.deg*0 - (0 + D.mult 0*(0) + D.mult 1*(0) + D.mult 2*(0) + D.mult 3*(0) + D.mult 4*(-1) + D.mult 5*(0)) at v4
      have v5 := hd.2.2 ⟨0,![0,0,0,0,0,-1]⟩ (by unfold IsMinusOneClass; decide)
      change 1 ≤ D.deg*0 - (0 + D.mult 0*(0) + D.mult 1*(0) + D.mult 2*(0) + D.mult 3*(0) + D.mult 4*(0) + D.mult 5*(-1)) at v5
      have dd : D.deg = 3 := by omega
      rw [dd,show D.mult 0 = 1 by omega,show D.mult 1 = 1 by omega,show D.mult 2 = 1 by omega,show D.mult 3 = 1 by omega,show D.mult 4 = 1 by omega,show D.mult 5 = 1 by omega] at hq
      norm_num at hq
  · intro D
    have l (h : IsNumericallyAmpleDP 7 D) : 2 ≤ inter D (antiCanonK 7) := by
      obtain ⟨p,u,_⟩ := hod (by decide) D h
      norm_num at u
      have := h.2.1
      by_contra! e
      have t : inter D (antiCanonK 7) = 1 := by omega
      rw [t] at u
      omega
    refine ⟨l,?_,?_⟩
    · rintro ⟨h,e⟩
      have t := l h
      obtain ⟨_,u,f⟩ := hod (by decide) D h
      have q := h.2.1
      have r := rr D
      have v : inter D (antiCanonK 7) = 2 := by omega
      rw [v] at u
      norm_num at u
      have w : D = picSmul 1 (antiCanonK 7) := f 1 (by norm_num; omega) (by norm_num; omega)
      simpa [picSmul,antiCanonK] using w
    · rintro rfl
      exact ⟨amp 7 (by decide),by decide⟩
  · intro D
    refine ⟨fun h => (hod (by decide) D h).1,?_,?_⟩
    · rintro ⟨h,e⟩
      obtain ⟨p,u,f⟩ := hod (by decide) D h
      have q := h.2.1
      have r := rr D
      norm_num at u
      rcases (show inter D (antiCanonK 8) = 1 ∨ inter D (antiCanonK 8) = 2 by omega) with t|t
      · rw [t] at u
        left
        have w := f 1 (by norm_num; omega) (by norm_num; omega)
        simpa [picSmul,antiCanonK] using w
      rw [t] at u
      right
      apply f 2 (by norm_num; omega)
      suffices inter D D ≠ 2 by norm_num; omega
      intro z
      let E := picAdd D (picSmul (-1) (antiCanonK 8))
      have l : inter D E = 0 := by unfold E; rw [bil,t,z]; decide
      have m : inter E (antiCanonK 8) = 1 := by
        unfold E
        rw [comm,bil,comm (antiCanonK 8) D,t,aa]
        decide
      have a : IsMinusOneClass E := by
        constructor
        · change inter E (picAdd D (picSmul (-1) (antiCanonK 8))) = _
          rw [bil,comm E D,l,m]
          decide
        rw [neg,m]
      have := h.2.2 E a
      omega
    · rintro (rfl|rfl)
      · exact ⟨amp 8 (by decide),by decide⟩
      refine ⟨⟨by decide,by decide,?_⟩,by decide⟩
      intro E h
      rw [comm,pe]
      have := h.2
      rw [neg] at this
      omega
  · refine ⟨by decide,by decide,⟨by decide,by decide,?_⟩,by decide,by decide,by decide⟩
    intro E h
    rw [comm,pe]
    have := h.2
    rw [neg] at this
    omega
  · refine ⟨by decide,?_,by decide,fun h => (by decide : ¬ 0 < inter (antiCanonK 9) (antiCanonK 9)) h.2.1⟩
    intro E h
    rw [comm]
    have := h.2
    rw [neg] at this
    omega
  · intro k hk
    have := rr (ampleFamily k)
    refine ⟨?_,?_,?_,?_⟩
    all_goals
      simp only [inter,sm,ampleFamily,antiCanonK,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at this ⊢
      nlinarith
