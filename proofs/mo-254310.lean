import OMAStatements.S_mo_254310
import Mathlib

/-!
Cramer's rule makes coefficients integral on smooth charts. The
index-five cone has a height-two lattice point whose last coordinate
cannot be written as a sum of two last coordinates of height-one rays.
A larger unimodular cone suffices for the stated covering condition.
-/

open OMA.S_mo_254310 in
theorem OMA.solution : type_of% @OMA.S_mo_254310.main := by
  let L (f : Vec4 → ℤ) := (∀ a x, f (vecSmul a x) = a * f x) ∧
    (∀ x y, f (vecAdd x y) = f x + f y)
  have lin (b c d) : L (fun x => det4 x b c d) := by
    constructor
    · intro a x
      simp only [vecSmul, det4]
      ring
    · intro x y
      simp only [vecAdd, det4]
      ring
  have rot (a b c d) : det4 a b c d = -det4 b c d a := by
    unfold det4 det3 det2
    ring
  have dup (a b c d : Vec4) (h : a = b ∨ a = c ∨ a = d) : det4 a b c d = 0 := by
    rcases h with rfl | rfl | rfl <;> unfold det4 det3 det2 <;> ring
  have line (σ : SimpCone4) : L (reidSum σ) := by
    have e (x) : reidSum σ x = det4 x σ.r1 σ.r2 σ.r3 - det4 x σ.r2 σ.r3 σ.r0 +
        det4 x σ.r3 σ.r0 σ.r1 - det4 x σ.r0 σ.r1 σ.r2 := by
      unfold reidSum cramer0 cramer1 cramer2 cramer3
      rw [rot σ.r0 x, rot σ.r0 σ.r1 x, rot σ.r1 x, rot σ.r0 σ.r1 σ.r2,
        rot σ.r1 σ.r2 x, rot σ.r2 x]
      ring
    constructor
    · intro a x
      simp only [e, (lin _ _ _).1]
      ring
    · intro x y
      simp only [e, (lin _ _ _).2]
      ring
  have expand (f) (hf : L f) (m a b c d : ℤ) (x A B C D : Vec4)
      (h : vecSmul m x = vecAdd (vecAdd (vecSmul a A) (vecSmul b B))
        (vecAdd (vecSmul c C) (vecSmul d D))) :
      m * f x = a*f A + b*f B + (c*f C + d*f D) := by
    rw [← hf.1, h, hf.2, hf.2, hf.2, hf.1, hf.1, hf.1, hf.1]
  have integral (τ : SimpCone4) (x) (hs : IsSmooth τ) (hx : InCone τ x) :
      ∃ a b c d : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧
        x = vecAdd (vecAdd (vecSmul a τ.r0) (vecSmul b τ.r1))
          (vecAdd (vecSmul c τ.r2) (vecSmul d τ.r3)) := by
    obtain ⟨m,a,b,c,d,hm,ha,hb,hc,hd,h⟩ := hx
    have get (A B C D : Vec4) (i j k l : ℤ) (u : det4 A B C D = 1 ∨ det4 A B C D = -1)
        (e : vecSmul m x = vecAdd (vecAdd (vecSmul i A) (vecSmul j B))
          (vecAdd (vecSmul k C) (vecSmul l D))) : m ∣ i := by
      have q := expand (fun t => det4 t B C D) (lin B C D) m i j k l x A B C D e
      simp only [dup B B C D (Or.inl rfl), dup C B C D (Or.inr (Or.inl rfl)),
        dup D B C D (Or.inr (Or.inr rfl)), mul_zero, add_zero] at q
      rcases u with u | u
      · exact ⟨det4 x B C D, by rw [q, u, mul_one]⟩
      · exact ⟨-det4 x B C D, by rw [mul_neg, q, u]; ring⟩
    have cycle (A B C D : Vec4) (i j k l : ℤ)
        (e : vecSmul m x = vecAdd (vecAdd (vecSmul i A) (vecSmul j B))
          (vecAdd (vecSmul k C) (vecSmul l D))) :
        vecSmul m x = vecAdd (vecAdd (vecSmul j B) (vecSmul k C))
          (vecAdd (vecSmul l D) (vecSmul i A)) := by
      rw [e]
      simp only [vecAdd, Vec4.mk.injEq]
      exact ⟨by ring, by ring, by ring, by ring⟩
    unfold IsSmooth coneDet at hs
    have shift (A B C D) (h : det4 A B C D = 1 ∨ det4 A B C D = -1) :
        det4 B C D A = 1 ∨ det4 B C D A = -1 := by rw [rot] at h; omega
    have h1 := cycle _ _ _ _ _ _ _ _ h
    have h2 := cycle _ _ _ _ _ _ _ _ h1
    have h3 := cycle _ _ _ _ _ _ _ _ h2
    have s1 := shift _ _ _ _ hs
    have s2 := shift _ _ _ _ s1
    have s3 := shift _ _ _ _ s2
    obtain ⟨i, rfl⟩ := get _ _ _ _ _ _ _ _ hs h
    obtain ⟨j, rfl⟩ := get _ _ _ _ _ _ _ _ s1 h1
    obtain ⟨k, rfl⟩ := get _ _ _ _ _ _ _ _ s2 h2
    obtain ⟨l, rfl⟩ := get _ _ _ _ _ _ _ _ s3 h3
    refine ⟨i,j,k,l, nonneg_of_mul_nonneg_right ha hm, nonneg_of_mul_nonneg_right hb hm,
      nonneg_of_mul_nonneg_right hc hm, nonneg_of_mul_nonneg_right hd hm, ?_⟩
    cases x
    simp only [vecSmul, vecAdd, Vec4.mk.injEq, mul_assoc, ← mul_add] at h ⊢
    exact ⟨mul_left_cancel₀ hm.ne' h.1, mul_left_cancel₀ hm.ne' h.2.1,
      mul_left_cancel₀ hm.ne' h.2.2.1, mul_left_cancel₀ hm.ne' h.2.2.2⟩
  constructor
  · rintro σ fan hq hn ⟨hf, cover⟩
    constructor
    · refine ⟨hq.1, ?_⟩
      intro x hx hx0
      obtain ⟨τ, ht, h⟩ := cover x hx
      obtain ⟨hs,h0,h1,h2,h3⟩ := hf τ ht
      obtain ⟨a,b,c,d,ha,hb,hc,hd,e⟩ := integral τ x hs h
      have pos : 1 ≤ a+b+c+d := by
        by_contra! h
        rw [e, show a = 0 by omega, show b = 0 by omega, show c = 0 by omega,
          show d = 0 by omega] at hx0
        simp [vecSmul, vecAdd, vecZero] at hx0
      rw [e]
      simp only [(line σ).2, (line σ).1, h0.2, h1.2, h2.2, h3.2]
      nlinarith only [mul_nonneg (sub_nonneg.mpr pos) (sq_nonneg (coneDet σ))]
    · intro ht
      have ray (x) (hx : IsCrepantPoint σ x) : IsRayGenerator σ x := by
        have nz : x ≠ vecZero := by
          intro h
          have e := hx.2
          rw [h] at e
          have t := (line σ).1 0 vecZero
          simp [vecSmul, vecZero] at t
          exact hq.1 (e.symm.trans t)
        by_contra h
        have k := ht.2 x hx.1 nz h
        rw [hx.2] at k
        exact lt_irrefl _ k
      obtain ⟨τ, hτ, _⟩ := cover vecZero ⟨1,0,0,0,0, by decide, le_rfl, le_rfl,
        le_rfl, le_rfl, by simp [vecZero, vecAdd, vecSmul]⟩
      obtain ⟨hs,h0,h1,h2,h3⟩ := hf τ hτ
      let U (a b c d : Vec4) := det4 a b c d = 1 ∨ det4 a b c d = -1
      have sh (a b c d) (h : U a b c d) : U b c d a := by
        unfold U at h ⊢
        rw [rot] at h
        omega
      have sw (a b c d) (h : U a b c d) : U b a c d := by
        have e : det4 a b c d = -det4 b a c d := by unfold det4 det3 det2; ring
        unfold U at h ⊢
        omega
      have last (a b c d x) (h : U x a b c) (k : x=a ∨ x=b ∨ x=c ∨ x=d) : U d a b c := by
        rcases k with k | k | k | rfl
        · unfold U at h; rw [dup x a b c (Or.inl k)] at h; omega
        · unfold U at h; rw [dup x a b c (Or.inr (Or.inl k))] at h; omega
        · unfold U at h; rw [dup x a b c (Or.inr (Or.inr k))] at h; omega
        · exact h
      have two (a b c d x y : Vec4) (h : U x y a b)
          (hx : x=a ∨ x=b ∨ x=c ∨ x=d)
          (hy : y=a ∨ y=b ∨ y=c ∨ y=d) : U a b c d := by
        rcases hx with hx | hx | hx | hx <;> subst x
        · unfold U at h
          rw [dup a y a b (Or.inr (Or.inl rfl))] at h
          omega
        · unfold U at h
          rw [dup b y a b (Or.inr (Or.inr rfl))] at h
          omega
        · have q := last a b c d y (sh _ _ _ _ h) hy
          exact (sh _ _ _ _ q)
        · have q := last a b d c y (sh _ _ _ _ h) (hy.elim (fun e => (Or.inl e)) (fun hrest => hrest.elim (fun e => (Or.inr (Or.inl e))) (fun hrest => hrest.elim (fun e => (Or.inr (Or.inr (Or.inr e)))) (fun e => (Or.inr (Or.inr (Or.inl e)))))))
          exact (sh _ _ _ _ (sh _ _ _ _ (sw _ _ _ _ (sh _ _ _ _ (sh _ _ _ _ (sh _ _ _ _ q))))))
      have three (a b c d x y z : Vec4) (h : U x y z a)
          (hx : x=a ∨ x=b ∨ x=c ∨ x=d)
          (hy : y=a ∨ y=b ∨ y=c ∨ y=d)
          (hz : z=a ∨ z=b ∨ z=c ∨ z=d) : U a b c d := by
        rcases hx with hx | hx | hx | hx <;> subst x
        · unfold U at h
          rw [dup a y z a (Or.inr (Or.inr rfl))] at h
          omega
        · have q := two a b c d y z (sh _ _ _ _ h) hy hz
          exact q
        · have q := two a c b d y z (sh _ _ _ _ h) (hy.elim (fun e => (Or.inl e)) (fun hrest => hrest.elim (fun e => (Or.inr (Or.inr (Or.inl e)))) (fun hrest => hrest.elim (fun e => (Or.inr (Or.inl e))) (fun e => (Or.inr (Or.inr (Or.inr e))))))) (hz.elim (fun e => (Or.inl e)) (fun hrest => hrest.elim (fun e => (Or.inr (Or.inr (Or.inl e)))) (fun hrest => hrest.elim (fun e => (Or.inr (Or.inl e))) (fun e => (Or.inr (Or.inr (Or.inr e)))))))
          exact (sw _ _ _ _ (sh _ _ _ _ (sw _ _ _ _ (sh _ _ _ _ (sh _ _ _ _ q)))))
        · have q := two a d b c y z (sh _ _ _ _ h) (hy.elim (fun e => (Or.inl e)) (fun hrest => hrest.elim (fun e => (Or.inr (Or.inr (Or.inl e)))) (fun hrest => hrest.elim (fun e => (Or.inr (Or.inr (Or.inr e)))) (fun e => (Or.inr (Or.inl e)))))) (hz.elim (fun e => (Or.inl e)) (fun hrest => hrest.elim (fun e => (Or.inr (Or.inr (Or.inl e)))) (fun hrest => hrest.elim (fun e => (Or.inr (Or.inr (Or.inr e)))) (fun e => (Or.inr (Or.inl e))))))
          exact (sh _ _ _ _ (sw _ _ _ _ q))
      have four (a b c d x y z w : Vec4) (h : U x y z w )
          (hx : x=a ∨ x=b ∨ x=c ∨ x=d)
          (hy : y=a ∨ y=b ∨ y=c ∨ y=d)
          (hz : z=a ∨ z=b ∨ z=c ∨ z=d)
          (hw : w=a ∨ w=b ∨ w=c ∨ w=d) : U a b c d := by
        rcases hx with hx | hx | hx | hx <;> subst x
        · have q := three a b c d y z w (sh _ _ _ _ h) hy hz hw
          exact q
        · have q := three b a c d y z w (sh _ _ _ _ h) (hy.elim (fun e => (Or.inr (Or.inl e))) (fun hrest => hrest.elim (fun e => (Or.inl e)) (fun hrest => hrest.elim (fun e => (Or.inr (Or.inr (Or.inl e)))) (fun e => (Or.inr (Or.inr (Or.inr e))))))) (hz.elim (fun e => (Or.inr (Or.inl e))) (fun hrest => hrest.elim (fun e => (Or.inl e)) (fun hrest => hrest.elim (fun e => (Or.inr (Or.inr (Or.inl e)))) (fun e => (Or.inr (Or.inr (Or.inr e))))))) (hw.elim (fun e => (Or.inr (Or.inl e))) (fun hrest => hrest.elim (fun e => (Or.inl e)) (fun hrest => hrest.elim (fun e => (Or.inr (Or.inr (Or.inl e)))) (fun e => (Or.inr (Or.inr (Or.inr e)))))))
          exact (sw _ _ _ _ q)
        · have q := three c a b d y z w (sh _ _ _ _ h) (hy.elim (fun e => (Or.inr (Or.inl e))) (fun hrest => hrest.elim (fun e => (Or.inr (Or.inr (Or.inl e)))) (fun hrest => hrest.elim (fun e => (Or.inl e)) (fun e => (Or.inr (Or.inr (Or.inr e))))))) (hz.elim (fun e => (Or.inr (Or.inl e))) (fun hrest => hrest.elim (fun e => (Or.inr (Or.inr (Or.inl e)))) (fun hrest => hrest.elim (fun e => (Or.inl e)) (fun e => (Or.inr (Or.inr (Or.inr e))))))) (hw.elim (fun e => (Or.inr (Or.inl e))) (fun hrest => hrest.elim (fun e => (Or.inr (Or.inr (Or.inl e)))) (fun hrest => hrest.elim (fun e => (Or.inl e)) (fun e => (Or.inr (Or.inr (Or.inr e)))))))
          exact (sh _ _ _ _ (sh _ _ _ _ (sw _ _ _ _ (sh _ _ _ _ (sh _ _ _ _ (sh _ _ _ _ q))))))
        · have q := three d a b c y z w (sh _ _ _ _ h) (hy.elim (fun e => (Or.inr (Or.inl e))) (fun hrest => hrest.elim (fun e => (Or.inr (Or.inr (Or.inl e)))) (fun hrest => hrest.elim (fun e => (Or.inr (Or.inr (Or.inr e)))) (fun e => (Or.inl e))))) (hz.elim (fun e => (Or.inr (Or.inl e))) (fun hrest => hrest.elim (fun e => (Or.inr (Or.inr (Or.inl e)))) (fun hrest => hrest.elim (fun e => (Or.inr (Or.inr (Or.inr e)))) (fun e => (Or.inl e))))) (hw.elim (fun e => (Or.inr (Or.inl e))) (fun hrest => hrest.elim (fun e => (Or.inr (Or.inr (Or.inl e)))) (fun hrest => hrest.elim (fun e => (Or.inr (Or.inr (Or.inr e)))) (fun e => (Or.inl e)))))
          exact (sh _ _ _ _ q)
      exact hn (four _ _ _ _ _ _ _ _ hs (ray _ h0) (ray _ h1) (ray _ h2) (ray _ h3))
  · let A : Vec4 := ⟨1,0,0,0⟩
    let B : Vec4 := ⟨0,1,0,0⟩
    let C : Vec4 := ⟨0,0,1,0⟩
    let u : Vec4 := ⟨0,0,0,1⟩
    let D : Vec4 := ⟨-1,-1,-2,5⟩
    let E : Vec4 := ⟨-1,-1,-1,2⟩
    let S : SimpCone4 := ⟨A,B,C,D⟩
    let T : SimpCone4 := ⟨A,B,C,E⟩
    let F : SimpCone4 := ⟨A,B,C,⟨-1,-1,-1,1⟩⟩
    have unit (d : ℤ) (hd : d > 1) (h : d ∣ 1) : False :=
      (by omega : ¬ d ≤ 1) (Int.le_of_dvd (by decide) h)
    have pa : IsPrimitive A := ⟨by decide +kernel, fun d hd h => unit d hd h.1⟩
    have pb : IsPrimitive B := ⟨by decide +kernel, fun d hd h => unit d hd h.2.1⟩
    have pc : IsPrimitive C := ⟨by decide +kernel, fun d hd h => unit d hd h.2.2.1⟩
    have pd : IsPrimitive D := ⟨by decide +kernel, fun d hd h => unit d hd (dvd_neg.mp h.1)⟩
    have pe : IsPrimitive E := ⟨by decide +kernel, fun d hd h => unit d hd (dvd_neg.mp h.1)⟩
    have ds : coneDet S = 5 := rfl
    have dt : coneDet T = 2 := rfl
    have sm : IsSmooth F := Or.inl rfl
    have rs (v : Vec4) : reidSum S v = 5*(v.x0+v.x1+v.x2+v.x3) := by
      simp only [reidSum, cramer0, cramer1, cramer2, cramer3, det4, det3, det2, S, A, B, C, D]
      ring
    have rt (v : Vec4) : reidSum T v = 2*(v.x0+v.x1+v.x2+2*v.x3) := by
      simp only [reidSum, cramer0, cramer1, cramer2, cramer3, det4, det3, det2, T, A, B, C, E]
      ring
    have geom (v : Vec4) (h : InCone S v) :
        0 ≤ v.x3 ∧ 0 ≤ 5*v.x0+v.x3 ∧ 0 ≤ 5*v.x1+v.x3 ∧ 0 ≤ 5*v.x2+2*v.x3 := by
      obtain ⟨m,a,b,c,d,hm,ha,hb,hc,hd,e⟩ := h
      simp only [vecAdd, vecSmul, S, A, B, C, D, Vec4.mk.injEq] at e
      obtain ⟨e0,e1,e2,e3⟩ := e
      refine ⟨?_,?_,?_,?_⟩ <;> apply nonneg_of_mul_nonneg_right _ hm <;> linarith
    have uniq (v : Vec4) (h : IsCrepantPoint S v) : IsRayGenerator S v ∨ v = u := by
      have g := geom v h.1
      have e := h.2
      rw [rs, ds] at e
      cases v
      dsimp only at g e
      simp only [IsRayGenerator, S, A, B, C, D, u, Vec4.mk.injEq]
      omega
    have hu : IsCrepantPoint S u :=
      ⟨⟨5,1,1,2,1,by decide,by decide,by decide,by decide,by decide, rfl⟩, rfl⟩
    have nu : ¬ IsRayGenerator S u := by unfold IsRayGenerator; decide +kernel
    refine ⟨S,u,F,F,F,T, ⟨by omega,pa,pb,pc,pd⟩,
      ⟨by unfold IsSmooth; omega, ⟨u,Or.inr rfl⟩, ⟨u,Or.inl rfl⟩,
        ⟨⟨0,0,1,-2⟩,Or.inr rfl⟩, ⟨u,Or.inl rfl⟩⟩,
      ⟨by omega,?_⟩, ?_, hu,nu, fun v h k => (uniq v h).resolve_left k, ?_,sm,sm,sm,
      ⟨by omega,pa,pb,pc,pe⟩, ⟨by unfold IsSmooth; omega, ⟨u,Or.inr rfl⟩,
        ⟨u,Or.inl rfl⟩, ⟨u,Or.inr rfl⟩, ⟨u,Or.inl rfl⟩⟩, ⟨by omega,?_⟩, ?_⟩
    · intro v hv hn
      have g := geom v hv
      rw [rs, ds]
      cases v
      dsimp only at g ⊢
      simp only [vecZero, ne_eq, Vec4.mk.injEq] at hn
      omega
    · intro h
      have z := h.2 u hu.1 (by decide +kernel) nu
      rw [hu.2] at z
      exact lt_irrefl _ z
    · rintro fan ⟨hf,hc⟩
      let w : Vec4 := ⟨0,0,-1,3⟩
      have hw : InCone S w := ⟨5,3,3,1,3,by decide,by decide,by decide,by decide,by decide,rfl⟩
      obtain ⟨τ,hτ,hin⟩ := hc w hw
      obtain ⟨hs,h0,h1,h2,h3⟩ := hf τ hτ
      obtain ⟨a,b,c,d,ha,hb,hc',hd,e⟩ := integral τ w hs hin
      have count : a+b+c+d = 2 := by
        have q : reidSum S w = 10 := rfl
        rw [e] at q
        simp only [(line S).1, (line S).2, h0.2,h1.2,h2.2,h3.2,ds] at q
        omega
      have bound (v) (hv : IsCrepantPoint S v) (i : ℤ) (hi : 0 ≤ i) :
          0 ≤ i*v.x3 ∧ (i*v.x3 ≤ i ∨ 5 ≤ i*v.x3) := by
        rcases uniq v hv with (rfl | rfl | rfl | rfl) | rfl <;>
          norm_num [S,A,B,C,D,u] <;> omega
      have b0 := bound _ h0 a ha
      have b1 := bound _ h1 b hb
      have b2 := bound _ h2 c hc'
      have b3 := bound _ h3 d hd
      have x := congrArg Vec4.x3 e
      simp only [vecSmul, vecAdd, w] at x
      omega
    · intro v hv hn nr
      obtain ⟨m,a,b,c,d,hm,ha,hb,hc,hd,e⟩ := hv
      simp only [vecAdd, vecSmul, T, A, B, C, E, Vec4.mk.injEq] at e
      obtain ⟨e0,e1,e2,e3⟩ := e
      have g : 0 ≤ v.x3 ∧ 0 ≤ 2*v.x0+v.x3 ∧ 0 ≤ 2*v.x1+v.x3 ∧ 0 ≤ 2*v.x2+v.x3 := by
        refine ⟨?_,?_,?_,?_⟩ <;> apply nonneg_of_mul_nonneg_right _ hm <;> linarith
      rw [rt,dt]
      cases v
      dsimp only at g ⊢
      simp only [vecZero, ne_eq, Vec4.mk.injEq] at hn
      simp only [IsRayGenerator,T,A,B,C,E,Vec4.mk.injEq] at nr
      omega
    · intro v hv
      have g := geom v hv
      left
      refine ⟨1,v.x0+v.x3,v.x1+v.x3,v.x2+v.x3,v.x3,by decide,by omega,by omega,
        by omega,g.1,?_⟩
      cases v
      simp [vecSmul, vecAdd, F, A, B, C]
