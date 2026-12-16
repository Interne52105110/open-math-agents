import OMAStatements.S_mo_452952
import Mathlib

/-!
Use coordinates along the axis, along the square edge and normal to the square.
Crossing a square exchanges the first two up to sign. Turning to a different
square then creates a new factor of two in the denominator of the height.
-/

set_option maxHeartbeats 600000 in
open OMA.S_mo_452952 in
open scoped RealInnerProductSpace in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_452952.main) := by
  classical
  rintro ⟨n, hn, g, nice, _, diff⟩
  let r := Real.sqrt 3
  have hr : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have rp : 0 < r := Real.sqrt_pos.2 (by norm_num)
  let A (f : E3 ≃ᵃⁱ[ℝ] E3) (x : E3) := 6 * f.symm x 2 - 3
  let H (f : E3 ≃ᵃⁱ[ℝ] E3) (i : Fin 3) (x : E3) :=
    ![2*r*f.symm x 1, 3-3*f.symm x 0-r*f.symm x 1, 3*f.symm x 0-r*f.symm x 1] i
  let B (f : E3 ≃ᵃⁱ[ℝ] E3) (i : Fin 3) (x : E3) := H f (i+2) x - H f (i+1) x
  let P (f : E3 ≃ᵃⁱ[ℝ] E3) (i : Fin 3) (z t : ℝ) := f (WithLp.toLp 2
    ![![1/2, (3-t)/4, (1+t)/4] i, ![r*t/6, r*(1-t/3)/4, r*(1-t/3)/4] i, z] : E3)
  have cases3 (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide
  have v2 (a b c : ℝ) : ![a,b,c] (2 : Fin 3) = c := rfl
  have f11 : (1:Fin 3)+1 = 2 := rfl
  have f12 : (1:Fin 3)+2 = 0 := rfl
  have f21 : (2:Fin 3)+1 = 0 := rfl
  have f22 : (2:Fin 3)+2 = 1 := rfl
  have coords (f : E3 ≃ᵃⁱ[ℝ] E3) (i : Fin 3) (z t : ℝ) :
      A f (P f i z t) = 6*z-3 ∧ B f i (P f i z t) = 0 ∧ H f i (P f i z t) = t := by
    rcases cases3 i with rfl|rfl|rfl <;> refine ⟨?_,?_,?_⟩ <;> norm_num [v2,f11,f12,f21,f22,A, B, H, P, AffineIsometryEquiv.symm_apply_apply] <;> ring_nf <;> norm_num [hr] <;> ring
  have metric (f : E3 ≃ᵃⁱ[ℝ] E3) (i : Fin 3) (x y : E3) :
      36 * dist x y ^ 2 = (A f x - A f y)^2 + (B f i x - B f i y)^2 +
        3*(H f i x - H f i y)^2 := by
    rw [← f.symm.isometry.dist_eq x y, dist_eq_norm, ← real_inner_self_eq_norm_sq,
      PiLp.inner_apply, Fin.sum_univ_three]
    rcases cases3 i with rfl|rfl|rfl <;> norm_num [v2,f11,f12,f21,f22,A, B, H, Real.inner_apply, PiLp.sub_apply] <;>
      ring_nf <;> simp [hr] <;> ring
  have image_mem (f : E3 ≃ᵃⁱ[ℝ] E3) (S : Set E3) (w : E3) :
      f w ∈ f '' S ↔ w ∈ S := by
    constructor
    · rintro ⟨u,hu,e⟩
      exact f.injective e ▸ hu
    exact fun h => ⟨w,h,rfl⟩
  have mem (f : E3 ≃ᵃⁱ[ℝ] E3) (i : Fin 3) (x : E3) :
      x ∈ f '' prism ↔ -3 ≤ A f x ∧ A f x ≤ 3 ∧ 0 ≤ H f i x ∧
        B f i x ≤ 3-H f i x ∧ -B f i x ≤ 3-H f i x := by
    obtain ⟨w,rfl⟩ := f.surjective x
    rw [image_mem]
    let y := w
    have e : y ∈ prism ↔ 0 ≤ r*y 1 ∧ r*y 1 ≤ 3*y 0 ∧ r*y 1 ≤ 3*(1-y 0) ∧
        0 ≤ y 2 ∧ y 2 ≤ 1 := by
      change (0 ≤ y 1 ∧ y 1 ≤ r*y 0 ∧ y 1 ≤ r*(1-y 0) ∧ _) ↔ _
      have h0 : 0 ≤ y 1 ↔ 0 ≤ r*y 1 := by rw [← mul_le_mul_iff_right₀ rp, mul_zero]
      rw [h0]
      have h (u : ℝ) : y 1 ≤ r*u ↔ r*y 1 ≤ 3*u := by
        rw [← mul_le_mul_iff_right₀ rp, ← mul_assoc, ← sq, hr]
      rw [h, h]
    change y ∈ prism ↔ _
    rw [e]
    unfold y
    rcases cases3 i with rfl|rfl|rfl <;> norm_num [v2,f11,f12,f21,f22,B, A, H, AffineIsometryEquiv.symm_apply_apply] <;> constructor <;> intro h <;>
      obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h <;> refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [h₁,h₂,h₃,h₄,h₅]
  have face (f : E3 ≃ᵃⁱ[ℝ] E3) (i : Fin 3) (x : E3) :
      x ∈ f '' squareFace i ↔ x ∈ f '' prism ∧ H f i x = 0 := by
    obtain ⟨y,rfl⟩ := f.surjective x
    rw [image_mem, image_mem]
    have h (a : ℝ) : y 1 = r*a ↔ r*y 1 = 3*a := by
      constructor
      · intro he
        rw [he, ← mul_assoc, ← sq, hr]
      · intro he
        apply mul_left_cancel₀ rp.ne'
        rw [← mul_assoc, ← sq, hr, he]
    unfold H
    rw [f.symm_apply_apply]
    rcases cases3 i with rfl|rfl|rfl
    · change (y ∈ prism ∧ y 1 = 0) ↔ y ∈ prism ∧ 2*r*y 1 = 0
      simp [rp.ne']
    · change (y ∈ prism ∧ y 1 = r*(1-y 0)) ↔ y ∈ prism ∧ 3-3*y 0-r*y 1 = 0
      rw [h]
      exact and_congr_right fun _ => by constructor <;> intro he <;> linarith only [he]
    · change (y ∈ prism ∧ y 1 = r*y 0) ↔ y ∈ prism ∧ 3*y 0-r*y 1 = 0
      rw [h]
      exact and_congr_right fun _ => by constructor <;> intro he <;> linarith only [he]
  have axis (f : E3 ≃ᵃⁱ[ℝ] E3) (i : Fin 3) : P f i 1 0 - P f i 0 0 = f.linear axisDir := by
    unfold P
    rw [← vsub_eq_sub, ← AffineIsometryEquiv.map_vsub]
    apply congrArg f.linearIsometryEquiv
    rw [vsub_eq_sub]
    ext j
    rcases cases3 j with rfl|rfl|rfl <;> norm_num [v2,axisDir, PiLp.single_apply, PiLp.sub_apply] <;> decide
  have proj (f : E3 ≃ᵃⁱ[ℝ] E3) (x y : E3) :
      A f x - A f y = 6 * ⟪f.linear axisDir, x-y⟫ := by
    obtain ⟨u,rfl⟩ := f.surjective x
    obtain ⟨v,rfl⟩ := f.surjective y
    have d : f u - f v = f.linear (u-v) := (f.map_vsub u v).symm
    rw [d]
    change _ = 6 * ⟪f.linearIsometryEquiv axisDir, f.linearIsometryEquiv (u-v)⟫
    rw [LinearIsometryEquiv.inner_map_map]
    unfold axisDir
    rw [EuclideanSpace.inner_single_left]
    norm_num [A, AffineIsometryEquiv.symm_apply_apply, PiLp.sub_apply]
    ring
  have onF (f : E3 ≃ᵃⁱ[ℝ] E3) (i : Fin 3) (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) :
      P f i z 0 ∈ f '' squareFace i := by
    obtain ⟨a,b,c⟩ := coords f i z 0
    rw [face, mem f i, a,b,c]
    exact ⟨⟨by linarith only [hz], by linarith only [hz'], le_rfl, by norm_num, by norm_num⟩, rfl⟩
  clear image_mem hr rp
  have swap (f k : E3 ≃ᵃⁱ[ℝ] E3) (i j : Fin 3) (eq : f '' squareFace i = k '' squareFace j)
      (ort : ⟪k.linear axisDir, f.linear axisDir⟫ = 0) :
      ∀ x, A f x = B k j x ∨ A f x = -B k j x := by
    let u := P f i 1 0
    let v := P f i 0 0
    have au : A f u = 3 := by unfold u; rw [(coords f i 1 0).1]; norm_num
    have av : A f v = -3 := by unfold v; rw [(coords f i 0 0).1]; norm_num
    have bu : B f i u = 0 := (coords f i 1 0).2.1
    have bv : B f i v = 0 := (coords f i 0 0).2.1
    have cu : H f i u = 0 := (coords f i 1 0).2.2
    have cv : H f i v = 0 := (coords f i 0 0).2.2
    have hu : u ∈ k '' squareFace j := by rw [← eq]; exact onF f i 1 zero_le_one le_rfl
    have hv : v ∈ k '' squareFace j := by rw [← eq]; exact onF f i 0 le_rfl zero_le_one
    rw [face, mem k j] at hu hv
    obtain ⟨⟨_,_,_,u₁,u₂⟩,u₃⟩ := hu
    obtain ⟨⟨_,_,_,v₁,v₂⟩,v₃⟩ := hv
    have ak : A k u = A k v := by
      apply sub_eq_zero.mp
      rw [proj, show u-v = _ from axis f i, ort, mul_zero]
    have m := (metric f i u v).symm.trans (metric k j u v)
    rw [au,av,bu,bv,cu,cv,ak,u₃,v₃] at m
    have e : B k j u - B k j v = 6 ∨ B k j u - B k j v = -6 :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (by nlinarith only [m])
    intro x
    have m₁ := (metric f i x u).symm.trans (metric k j x u)
    have m₂ := (metric f i x v).symm.trans (metric k j x v)
    rw [au,bu,cu,ak,u₃] at m₁
    rw [av,bv,cv,v₃] at m₂
    rcases e with e|e
    · left
      rw [show B k j u = 3 by linarith only [u₁,u₂,v₁,v₂,u₃,v₃,e]] at m₁
      rw [show B k j v = -3 by linarith only [u₁,u₂,v₁,v₂,u₃,v₃,e]] at m₂
      linarith only [m₁,m₂]
    · right
      rw [show B k j u = -3 by linarith only [u₁,u₂,v₁,v₂,u₃,v₃,e]] at m₁
      rw [show B k j v = 3 by linarith only [u₁,u₂,v₁,v₂,u₃,v₃,e]] at m₂
      linarith only [m₁,m₂]
  clear axis proj
  have cross (f k : E3 ≃ᵃⁱ[ℝ] E3) (i j : Fin 3)
      (inter : f '' prism ∩ k '' prism = f '' squareFace i)
      (eq : f '' squareFace i = k '' squareFace j)
      (ort : ⟪f.linear axisDir, k.linear axisDir⟫ = 0) :
      ∀ x, H k j x = -H f i x ∧ (A k x = B f i x ∨ A k x = -B f i x) ∧
        (B k j x = A f x ∨ B k j x = -A f x) := by
    have s := swap k f j i eq.symm ort
    have t := swap f k i j eq ((real_inner_comm _ _).trans ort)
    have zeros (u : ℝ) : A k (P f i (1/2) u) = 0 ∧ B k j (P f i (1/2) u) = 0 := by
      obtain ⟨a,b,_⟩ := coords f i (1/2) u
      constructor
      · rcases s (P f i (1/2) u) with e|e <;> linarith only [e,b]
      · rcases t (P f i (1/2) u) with e|e <;> linarith only [e,a]
    have m (x : E3) (u : ℝ) :
        (H f i x - u)^2 = (H k j x - H k j (P f i (1/2) u))^2 := by
      have e := (metric f i x (P f i (1/2) u)).symm.trans (metric k j x _)
      obtain ⟨a,b,c⟩ := coords f i (1/2) u
      rw [a,b,c,(zeros u).1,(zeros u).2] at e
      have h₁ := sq_eq_sq_iff_eq_or_eq_neg.mpr (s x)
      have h₂ := sq_eq_sq_iff_eq_or_eq_neg.mpr (t x)
      linarith only [e,h₁,h₂]
    have z : H k j (P f i (1/2) 0) = 0 :=
      ((face k j _).mp (by rw [← eq]; exact onF f i (1/2) (by norm_num) (by norm_num))).2
    have top : H k j (P f i (1/2) 3) = -3 := by
      have e := m (P f i (1/2) 3) 0
      obtain ⟨a,b,c⟩ := coords f i (1/2) 3
      rw [z,c,sub_zero,sub_zero] at e
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp e.symm with h|h
      · have bad : P f i (1/2) 3 ∈ f '' prism ∩ k '' prism := by
          rw [Set.mem_inter_iff, mem f i, mem k j, a,b,c,(zeros 3).1,(zeros 3).2,h]
          norm_num
        rw [inter, face] at bad
        linarith only [bad.2,c]
      exact h
    intro x
    refine ⟨?_,s x,?_⟩
    · have h := m x 0
      have e := m x 3
      rw [z] at h
      rw [top] at e
      linarith only [h,e]
    · exact sq_eq_sq_iff_eq_or_eq_neg.mp (sq_eq_sq_iff_eq_or_eq_neg.mpr (t x)).symm
  clear metric swap onF face
  choose i j h using fun l => (nice l).1
  have step (l : ZMod n) := cross _ _ _ _ (h l).1 (h l).2.symm (nice l).2
  have next (l : ZMod n) : j l ≠ i (l+1) := by
    intro he
    apply diff (l+1)
    rw [add_sub_cancel_right]
    ext x
    rw [mem (g l) (i l), mem (g (l+1+1)) (j (l+1))]
    obtain ⟨u,v,w⟩ := step l x
    obtain ⟨a,b,c⟩ := step (l+1) x
    rw [he] at u w
    have ha : A (g (l+1+1)) x = A (g l) x ∨ A (g (l+1+1)) x = -A (g l) x := by
      rcases b with b|b <;> rcases w with w|w <;> simp [b,w]
    have hb : B (g (l+1+1)) (j (l+1)) x = B (g l) (i l) x ∨
        B (g (l+1+1)) (j (l+1)) x = -B (g l) (i l) x := by
      rcases c with c|c <;> rcases v with v|v <;> simp [c,v]
    rw [a,u,neg_neg]
    clear u v w a b c
    rcases ha with ha|ha <;> rcases hb with hb|hb <;> rw [ha,hb] <;> 
      grind only
  clear mem cross nice diff
  have turn (f : E3 ≃ᵃⁱ[ℝ] E3) (a b : Fin 3) (ne : a ≠ b) (x : E3) :
      (2*H f b x = 3-H f a x+B f a x ∨ 2*H f b x = 3-H f a x-B f a x) ∧
      (B f b x = 2*H f a x+H f b x-3 ∨ B f b x = -(2*H f a x+H f b x-3)) := by
    have e : b = a+1 ∨ b = a+2 := by revert ne; fin_cases a <;> fin_cases b <;> decide
    have sum : H f a x + H f (a+1) x + H f (a+2) x = 3 := by
      rcases cases3 a with rfl|rfl|rfl <;> norm_num [H,v2,f11,f12,f21,f22] <;> ring
    have d : a+1+1 = a+2 ∧ a+1+2 = a ∧ a+2+1 = a ∧ a+2+2 = a+1 := by
      fin_cases a <;> decide
    unfold B
    rcases e with rfl|rfl
    · rw [d.1,d.2.1]
      exact ⟨Or.inr (by linarith only [sum]), Or.inl (by linarith only [sum])⟩
    · rw [d.2.2.1,d.2.2.2]
      exact ⟨Or.inl (by linarith only [sum]), Or.inr (by linarith only [sum])⟩
  let x := P (g 0) (i 0) (1/2) 0
  have inv (m : ℕ) : ∃ a b c : ℤ,
      (2:ℝ)^m * A (g m) x = 2*a ∧
      (2:ℝ)^m * B (g m) (i m) x = b ∧
      (2:ℝ)^m * H (g m) (i m) x = c ∧
      (3*(2:ℤ)^m+c)%2 = 1 := by
    induction m with
    | zero =>
      refine ⟨0,0,0,?_⟩
      obtain ⟨aa,bb,cc⟩ := coords (g 0) (i 0) (1/2) 0
      norm_num [x,aa,bb,cc]
    | succ m ih =>
      obtain ⟨a,b,c,ha,hb,hc,odd⟩ := ih
      simp only [Nat.cast_succ, pow_succ]
      obtain ⟨h₁,h₂,h₃⟩ := step m x
      obtain ⟨u,v⟩ := turn _ _ _ (next m) x
      obtain ⟨d,hd⟩ : ∃ d : ℤ, 2^m * A (g ((m : ZMod n)+1)) x = (d:ℝ) := by
        rcases h₂ with e|e
        · exact ⟨b,by rw [e,hb]⟩
        · exact ⟨-b,by rw [e,mul_neg,hb,Int.cast_neg]⟩
      obtain ⟨e,he⟩ : ∃ e : ℤ, 2^m * B (g ((m : ZMod n)+1)) (j m) x = 2*(e:ℝ) := by
        rcases h₃ with h|h
        · exact ⟨a,by rw [h,ha]⟩
        · exact ⟨-a,by rw [h,mul_neg,ha,Int.cast_neg,mul_neg]⟩
      rw [h₁] at u v
      obtain ⟨k,hk,ko⟩ : ∃ k : ℤ, 2^m*2 * H (g ((m : ZMod n)+1)) (i ((m : ZMod n)+1)) x = (k:ℝ) ∧
          k%2 = 1 := by
        rcases u with h|h
        · refine ⟨3*2^m+c+2*e,?_,by omega⟩
          push_cast
          linear_combination (2:ℝ)^m * h + hc + he
        · refine ⟨3*2^m+c-2*e,?_,by omega⟩
          push_cast
          linear_combination (2:ℝ)^m * h + hc - he
      have hh : ∃ l : ℤ, 2^m*2 * B (g ((m : ZMod n)+1)) (i ((m : ZMod n)+1)) x = (l:ℝ) := by
        rcases v with h|h
        · refine ⟨-4*c+k-6*2^m,?_⟩
          push_cast
          linear_combination 2*(2:ℝ)^m * h - 4*hc + hk
        · refine ⟨-(-4*c+k-6*2^m),?_⟩
          push_cast
          linear_combination 2*(2:ℝ)^m * h + 4*hc - hk
      obtain ⟨l,hl⟩ := hh
      refine ⟨d,l,k,?_,hl,hk,by omega⟩
      linear_combination 2*hd
  obtain ⟨a,b,c,_,_,hc,odd⟩ := inv n
  have zero : H (g 0) (i 0) x = 0 := (coords _ _ _ _).2.2
  rw [ZMod.natCast_self,zero,mul_zero] at hc
  have eq : c = 0 := by exact_mod_cast hc.symm
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [hm,pow_succ] at odd
  omega
