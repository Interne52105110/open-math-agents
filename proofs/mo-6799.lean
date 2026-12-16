import OMAStatements.S_mo_6799
import Mathlib

/-!
Exactness lifts the difference on the overlap. Differences of local lifts
give the two chart corrections. The coefficient of degree one detects
the obstruction. At the fat point use a determinant and linear polynomials.
-/

open OMA.S_mo_6799 in
theorem OMA.solution : type_of% @OMA.S_mo_6799.main := by
  have az (A : AbGrp) (x) : A.add x A.zero = x := by rw [A.add_comm, A.zero_add]
  have an (A : AbGrp) (x) : A.add x (A.neg x) = A.zero := by
    rw [A.add_comm, A.add_left_neg]
  have uniq (A : AbGrp) (x y) (h : A.add x y = A.zero) : y = A.neg x := by
    have e := congrArg (A.add (A.neg x)) h
    rw [← A.add_assoc, A.add_left_neg, A.zero_add, az] at e
    exact e
  have mz {A B : AbGrp} (f : AbHom A B) : f.toFun A.zero = B.zero := by
    have e := f.map_add A.zero A.zero
    rw [A.zero_add] at e
    have t := congrArg (B.add (B.neg (f.toFun A.zero))) e
    rw [← B.add_assoc, B.add_left_neg, B.zero_add] at t
    exact t.symm
  have mn {A B : AbGrp} (f : AbHom A B) (x) :
      f.toFun (A.neg x) = B.neg (f.toFun x) := by
    apply uniq
    rw [← f.map_add, an, mz]
  have swap (A : AbGrp) (a b c d) :
      A.add (A.add a (A.neg b)) (A.neg (A.add c (A.neg d))) =
      A.add (A.add a (A.neg c)) (A.neg (A.add b (A.neg d))) := by
    have aux (x) : A.neg (A.add x (A.neg d)) = A.add (A.neg x) d := by
      symm
      apply uniq
      rw [A.add_comm (A.neg x), ← A.add_assoc, A.add_assoc x, A.add_left_neg, az, an]
    rw [aux, aux, A.add_assoc, A.add_assoc a (A.neg c), ← A.add_assoc (A.neg b),
      A.add_comm (A.neg b), A.add_assoc (A.neg c)]
  have localOne (K : FieldData) : ∃ l₀ : (p1TrivialBundleSystem K).homI₀.Carrier,
      (p1TrivialBundleSystem K).π₀.toFun l₀ = K.one := by
    refine ⟨⟨⟨fun n => if n = 1 then K.one else K.zero, 2, ?_⟩, rfl⟩, rfl⟩
    intro n hn
    exact if_neg (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S f l
    have diff (l' : LocalLift S f) :
        ∃ (x : S.homK₀.Carrier) (y : S.homK₁.Carrier),
          S.ι₀.toFun x = S.homI₀.add l.l₀ (S.homI₀.neg l'.l₀) ∧
          S.ι₁.toFun y = S.homI₁.add l.l₁ (S.homI₁.neg l'.l₁) := by
      obtain ⟨x,hx⟩ := S.exact₀ (S.homI₀.add l.l₀ (S.homI₀.neg l'.l₀))
        (by rw [AbHom.map_add, mn, l.lift₀, l'.lift₀, an])
      obtain ⟨y,hy⟩ := S.exact₁ (S.homI₁.add l.l₁ (S.homI₁.neg l'.l₁))
        (by rw [AbHom.map_add, mn, l.lift₁, l'.lift₁, an])
      exact ⟨x,y,hx,hy⟩
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨d,h⟩ := S.exact₀₁
        (S.homI₀₁.add (S.resI₀.toFun l.l₀) (S.homI₀₁.neg (S.resI₁.toFun l.l₁)))
        (by rw [AbHom.map_add, mn, ← S.resQ₀_π₀, ← S.resQ₁_π₁, l.lift₀, l.lift₁, f.compat, an])
      exact ⟨d,h,fun e he => S.ι₀₁_inj e d (Eq.trans he h.symm)⟩
    · intro l' d e hd he
      obtain ⟨x,y,hx,hy⟩ := diff l'
      refine ⟨x,y,S.ι₀₁_inj _ _ ?_⟩
      unfold IsObstructionCocycle at hd he
      rw [AbHom.map_add, mn, hd, he, AbHom.map_add, mn, ← S.resI₀_ι₀, ← S.resI₁_ι₁,
        hx, hy, AbHom.map_add, mn, AbHom.map_add, mn, swap]
    · intro d hd
      unfold IsObstructionCocycle at hd
      constructor
      · rintro ⟨g,hg⟩
        obtain ⟨x,y,hx,hy⟩ := diff ⟨g.g₀,g.g₁,hg.1,hg.2⟩
        dsimp only at hx hy
        refine ⟨x,y,S.ι₀₁_inj _ _ ?_⟩
        rw [hd, AbHom.map_add, mn, ← S.resI₀_ι₀, ← S.resI₁_ι₁, hx, hy,
          AbHom.map_add, mn, AbHom.map_add, mn, swap, g.compat, an]
        have nz := uniq S.homI₀₁ _ _ (S.homI₀₁.zero_add S.homI₀₁.zero)
        rw [← nz, az]
      · rintro ⟨x,y,rfl⟩
        refine ⟨⟨S.homI₀.add l.l₀ (S.homI₀.neg (S.ι₀.toFun x)),
          S.homI₁.add l.l₁ (S.homI₁.neg (S.ι₁.toFun y)), ?_⟩, ?_⟩
        · rw [AbHom.map_add, mn, AbHom.map_add, mn, S.resI₀_ι₀, S.resI₁_ι₁]
          rw [AbHom.map_add, mn] at hd
          have aux (A : AbGrp) (a b c e)
              (h : A.add c (A.neg e) = A.add a (A.neg b)) :
              A.add a (A.neg c) = A.add b (A.neg e) := by
            have z := swap A a b c e
            rw [← h, an] at z
            have t := congrArg (fun w => A.add w (A.add b (A.neg e))) z
            rw [A.zero_add, A.add_assoc, A.add_left_neg, az] at t
            exact t.symm
          exact aux _ _ _ _ _ hd
        · unfold IsGlobalLift
          dsimp only
          constructor
          · rw [AbHom.map_add, mn, S.π₀_ι₀, ← uniq _ _ _ (S.homQ₀.zero_add S.homQ₀.zero), az, l.lift₀]
          · rw [AbHom.map_add, mn, S.π₁_ι₁, ← uniq _ _ _ (S.homQ₁.zero_add S.homQ₁.zero), az, l.lift₁]
  · intro K
    obtain ⟨x,hx⟩ := localOne K
    change x.val.val 1 = K.one at hx
    constructor
    · refine ⟨⟨x,polyZero K,hx,rfl⟩,
        laurAdd ((resPos K).toFun x.val) (laurNeg ((resNeg K).toFun (polyZero K))), rfl, ?_⟩
      rintro ⟨a,b,h⟩
      have e := congrArg (fun z : LaurFun K => z.val 1) h
      change K.add (x.val.val 1) (K.neg K.zero) = K.add (a.val.val 1) (K.neg K.zero) at e
      have z := K.add_left_neg K.zero
      rw [K.add_comm, K.zero_add] at z
      rw [hx, a.property.2, z, K.zero_add, K.add_comm, K.zero_add] at e
      exact K.zero_ne_one e.symm
    · rintro ⟨g,hg⟩
      have e := congrArg (fun z : LaurFun K => z.val 1) g.compat
      exact K.zero_ne_one (Eq.trans e.symm hg.1)
  · intro K
    refine ⟨localOne K, ?_⟩
    let p : PolyFun K := ⟨fun n => if n = 0 then K.one else K.zero,
      1, fun _ hn => if_neg (by omega)⟩
    refine ⟨⟨p,p,?_⟩,rfl,rfl⟩
    change (resPos K).toFun p = (resNeg K).toFun p
    apply Subtype.ext
    funext n
    dsimp only [resPos,resNeg,p]
    split_ifs <;> grind
  · intro K
    refine ⟨?_, ?_, ?_⟩
    · intro u v _ _ h
      obtain ⟨a,b,h₁,h₂,h₃⟩ := h K.one K.zero K.zero
      obtain ⟨c,d,h₄,h₅,h₆⟩ := h K.zero K.one K.zero
      obtain ⟨e,f,h₇,h₈,h₉⟩ := h K.zero K.zero K.one
      let _ : Add K.Carrier := ⟨K.add⟩
      let _ : Mul K.Carrier := ⟨K.mul⟩
      let _ : Neg K.Carrier := ⟨K.neg⟩
      let _ : Zero K.Carrier := ⟨K.zero⟩
      let _ : One K.Carrier := ⟨K.one⟩
      let _ : CommRing K.Carrier := CommRing.ofMinimalAxioms K.add_assoc K.zero_add
        K.add_left_neg K.mul_assoc K.mul_comm K.one_mul K.left_distrib
      have det (x y z r s t : K.Carrier) :
          (a*x+b*r)*((c*y+d*s)*(e*z+f*t)-(c*z+d*t)*(e*y+f*s)) -
          (a*y+b*s)*((c*x+d*r)*(e*z+f*t)-(c*z+d*t)*(e*x+f*r)) +
          (a*z+b*t)*((c*x+d*r)*(e*y+f*s)-(c*y+d*s)*(e*x+f*r)) = 0 := by ring
      have E := det (u.val 2 0) (u.val 1 1) (u.val 0 2) (v.val 2 0) (v.val 1 1) (v.val 0 2)
      change a * u.val 2 0 + b * v.val 2 0 = 1 at h₁
      change a * u.val 1 1 + b * v.val 1 1 = 0 at h₂
      change a * u.val 0 2 + b * v.val 0 2 = 0 at h₃
      change c * u.val 2 0 + d * v.val 2 0 = 0 at h₄
      change c * u.val 1 1 + d * v.val 1 1 = 1 at h₅
      change c * u.val 0 2 + d * v.val 0 2 = 0 at h₆
      change e * u.val 2 0 + f * v.val 2 0 = 0 at h₇
      change e * u.val 1 1 + f * v.val 1 1 = 0 at h₈
      change e * u.val 0 2 + f * v.val 0 2 = 1 at h₉
      rw [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉] at E
      apply K.zero_ne_one
      change (0 : K.Carrier) = 1
      simpa using E.symm
    · intro p q r
      refine ⟨?_,rfl⟩
      simp [InFatIdeal,fatGlobalLift,bivAdd,bivMulX2,bivMulXY,bivMulY2,K.zero_add]
    · intro q
      let p (x y z : K.Carrier) : BivPoly K :=
        ⟨fun i j => if i + j ≥ 2 then K.zero else if i = 1 then y else if j = 1 then z else x,
         2, fun _ _ h => if_pos h⟩
      refine ⟨p q.c20 q.c30 q.c21, p q.c11 K.zero K.zero, p q.c02 q.c12 q.c03, ?_⟩
      have h (x) : K.add x K.zero = x := by rw [K.add_comm, K.zero_add]
      simp [fatConormalMap,fatProj,fatGlobalLift,bivAdd,bivMulX2,bivMulXY,bivMulY2,p,K.zero_add,h]
