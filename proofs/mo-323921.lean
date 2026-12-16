import OMAStatements.S_mo_323921
import Mathlib

/-!
The syzygies leave three coordinates free. Project onto the surviving
coordinates in each degree and subtract the dimension of the derivations.
In high degrees the Euler vector adjusts any lift to kill a forbidden entry.
-/

set_option maxHeartbeats 600000 in
open OMA.S_mo_323921 Module in
theorem OMA.solution : type_of% @OMA.S_mo_323921.main := by
  have sg (n : ℕ) : inSemigroup n ↔ n = 0 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ 10 ≤ n := by
    unfold inSemigroup
    constructor
    · rintro ⟨a,b,c,d,h⟩
      by_cases h2 : 2 ≤ a+b+c+d
      · omega
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> by_cases hd : d = 0 <;> omega
    · intro h
      induction n using Nat.strong_induction_on with
      | h n ih =>
        by_cases hn : 15 ≤ n
        · obtain ⟨a,b,c,d,he⟩ := ih (n-5) (by omega) (by omega)
          exact ⟨a+1,b,c,d,by omega⟩
        interval_cases n <;> try omega
        · exact ⟨0,0,0,0,rfl⟩
        · exact ⟨1,0,0,0,rfl⟩
        · exact ⟨0,1,0,0,rfl⟩
        · exact ⟨0,0,1,0,rfl⟩
        · exact ⟨0,0,0,1,rfl⟩
        · exact ⟨2,0,0,0,rfl⟩
        · exact ⟨1,1,0,0,rfl⟩
        · exact ⟨1,0,1,0,rfl⟩
        · exact ⟨1,0,0,1,rfl⟩
        · exact ⟨0,1,0,1,rfl⟩
  let P (z : ℤ) := z = 0 ∨ (5 ≤ z ∧ z ≠ 9)
  have si (z : ℤ) : inSemigroupInt z ↔ P z := by
    simp only [inSemigroupInt, sg, P]
    constructor
    · rintro ⟨n,h,h'⟩
      omega
    · intro h
      exact ⟨z.toNat,by omega,by omega⟩
  have hom (d : ℤ) (v : Fin 5 → ℚ) : v ∈ HomSub d ↔
      (¬ P (12+d) → v 0 = 0) ∧ (¬ P (13+d) → v 1 = 0) ∧
      (¬ P (14+d) → v 2 = 0) ∧ (¬ P (15+d) → v 3 = 0) ∧
      (¬ P (16+d) → v 4 = 0) ∧ v 1 = v 0 + v 2 ∧ v 4 = v 1 + v 3 := by
    change ((∀ i, ¬ inSemigroupInt (genWeight i + d) → v i = 0) ∧ syzMat.mulVec v = 0) ↔ _
    simp [si, genWeight, funext_iff, Fin.forall_fin_succ, syzMat, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ]
    grind
  have der (d : ℤ) (v : Fin 4 → ℚ) : v ∈ DerSub d ↔
      (¬ P (5+d) → v 0 = 0) ∧ (¬ P (6+d) → v 1 = 0) ∧
      (¬ P (7+d) → v 2 = 0) ∧ (¬ P (8+d) → v 3 = 0) := by
    change (∀ i, ¬ inSemigroupInt (varWeight i + d) → v i = 0) ↔ _
    simp [si, varWeight, Fin.forall_fin_succ]
  let J := Matrix.mulVecLin jacMat
  have je (v : Fin 4 → ℚ) : J v =
      ![-v 0 + 2*v 1 - v 2, -v 0 + v 1 + v 2 - v 3, -v 1 + 2*v 2 - v 3,
        3*v 0 - v 2 - v 3, 2*v 0 + v 1 - 2*v 3] := by
    funext i
    change jacMat.mulVec v i = _
    fin_cases i <;> simp [jacMat, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring
  have inc (d : ℤ) : JacSub d ≤ HomSub d := by
    rintro _ ⟨v,hv,rfl⟩
    change J v ∈ HomSub d
    rw [je, hom]
    clear sg si hom je
    change v ∈ DerSub d at hv
    rw [der] at hv
    unfold P at hv ⊢
    rcases hv with ⟨h0,h1,h2,h3⟩
    refine ⟨?_,?_,?_,?_,?_,by simp; ring,by simp; ring⟩
    · intro h
      simp
      rw [h0 (by omega), h1 (by omega), h2 (by omega)]
      norm_num
    · intro h
      simp
      rw [h0 (by omega), h1 (by omega), h2 (by omega), h3 (by omega)]
      norm_num
    · intro h
      simp
      rw [h1 (by omega), h2 (by omega), h3 (by omega)]
      norm_num
    · intro h
      simp
      rw [h0 (by omega), h2 (by omega), h3 (by omega)]
      norm_num
    · intro h
      simp
      rw [h0 (by omega), h1 (by omega), h3 (by omega)]
      norm_num
  have dim (d : ℤ) : finrank ℚ (T1Space d) + finrank ℚ (JacSub d) =
      finrank ℚ (HomSub d) := by
    have e := ((JacSub d).comap (HomSub d).subtype).finrank_quotient_add_finrank
    rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_eq,
      Submodule.range_subtype, inf_eq_right.mpr (inc d)] at e
    exact e
  have outside (d : ℤ) (hd : d < -10 ∨ -1 ≤ d) : finrank ℚ (T1Space d) = 0 := by
    have rev : HomSub d ≤ JacSub d := by
      intro v hv
      rw [hom] at hv
      rcases hv with ⟨h0,h1,h2,h3,h4,e,f⟩
      clear sg si hom inc dim
      rcases hd with hd | hd
      · have vz : v = 0 := by
          unfold P at h0 h1 h2 h3 h4
          have a : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 ∧ v 4 = 0 := by
            by_cases ha : d = -12
            · specialize h1 (by omega)
              specialize h2 (by omega)
              specialize h3 (by omega)
              grind
            by_cases hb : d = -13
            · specialize h0 (by omega)
              specialize h2 (by omega)
              specialize h3 (by omega)
              grind
            specialize h0 (by omega)
            specialize h1 (by omega)
            by_cases hc : d = -15
            · specialize h4 (by omega)
              grind
            specialize h3 (by omega)
            grind
          simpa [funext_iff, Fin.forall_fin_succ] using a
        rw [vz]
        exact zero_mem _
      · let y := (v 2 - v 3 + 3*v 0)/5
        let z := 2*y - v 0
        let w := -z - v 3
        let u (t : ℚ) : Fin 4 → ℚ := ![5*t,y+6*t,z+7*t,w+8*t]
        have lift (t : ℚ) : J (u t) = v := by
          rw [je]
          funext i
          fin_cases i <;> simp [u,w,z,y,f,e] <;> ring
        suffices ∃ t, u t ∈ DerSub d by
          obtain ⟨t,ht⟩ := this
          exact ⟨u t,ht,lift t⟩
        by_cases a : ¬ P (6+d)
        · refine ⟨-y/6, (der _ _).mpr ?_⟩
          unfold P at a ⊢
          exact ⟨fun h => by omega,fun _ => by change y+6*(-y/6) = 0; ring,
            fun h => by omega,fun h => by omega⟩
        by_cases b : ¬ P (7+d)
        · refine ⟨-z/7, (der _ _).mpr ?_⟩
          unfold P at b ⊢
          exact ⟨fun h => by omega,fun h => by omega,fun _ => by change z+7*(-z/7) = 0; ring,
            fun h => by omega⟩
        by_cases c : ¬ P (8+d)
        · refine ⟨-w/8, (der _ _).mpr ?_⟩
          unfold P at c ⊢
          exact ⟨fun h => by omega,fun h => by omega,fun h => by omega,
            fun _ => by change w+8*(-w/8) = 0; ring⟩
        exact ⟨0,(der _ _).mpr ⟨fun _ => mul_zero _,fun h => (a h).elim,
          fun h => (b h).elim,fun h => (c h).elim⟩⟩
    have h := dim d
    have e : finrank ℚ (JacSub d) = finrank ℚ (HomSub d) :=
      congrArg (fun S : Submodule ℚ (Fin 5 → ℚ) => finrank ℚ S) (le_antisymm (inc d) rev)
    omega
  have proj {m n : ℕ} (S : Submodule ℚ (Fin m → ℚ)) (i : Fin n → Fin m)
      (hin : ∀ v ∈ S, (∀ j, v (i j) = 0) → v = 0)
      (hs : ∀ w : Fin n → ℚ, ∃ v ∈ S, ∀ j, v (i j) = w j) :
      finrank ℚ S = n := by
    let L : S →ₗ[ℚ] (Fin n → ℚ) :=
      { toFun := fun v j => v.val (i j)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have bij : Function.Bijective L := by
      constructor
      · intro x y h
        apply Subtype.ext
        exact sub_eq_zero.mp (hin _ (S.sub_mem x.property y.property)
          (fun j => sub_eq_zero.mpr (congrFun h j)))
      · intro w
        obtain ⟨v,hv,h⟩ := hs w
        exact ⟨⟨v,hv⟩,funext h⟩
    rw [(LinearEquiv.ofBijective L bij).finrank_eq, finrank_pi, Fintype.card_fin]
  have jr (d : ℤ) (hd : d ≤ -2) : finrank ℚ (JacSub d) = finrank ℚ (DerSub d) := by
    have inj : Function.Injective (J.domRestrict (DerSub d)) := by
      intro x y h
      let v := x.val - y.val
      have hv : v ∈ DerSub d := (DerSub d).sub_mem x.property y.property
      have he : J v = 0 := (map_sub J x.val y.val).trans (sub_eq_zero.mpr h)
      rw [je] at he
      simp [funext_iff, Fin.forall_fin_succ] at he
      rw [der] at hv
      have alt : v 0 = 0 ∨ v 1 = 0 ∨ v 2 = 0 := by
        unfold P at hv
        by_cases a : d = -5
        · exact Or.inr (Or.inl (hv.2.1 (by omega)))
        exact Or.inl (hv.1 (by omega))
      apply Subtype.ext
      apply sub_eq_zero.mp
      change v = 0
      simp [funext_iff, Fin.forall_fin_succ]
      rcases he with ⟨h0,h1,h2,h3,h4⟩
      rcases alt with a|a|a <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h0,h1,h2,h3,h4,a]
    have e := LinearMap.finrank_range_of_inj inj
    rw [LinearMap.range_domRestrict] at e
    exact e
  clear je si
  have hom0 : finrank ℚ (HomSub (-10)) = 1 := by
    apply proj (m := 5) _ ![3]
    · intro v hv h
      rw [hom] at hv
      simp [Fin.forall_fin_succ, funext_iff] at h ⊢
      norm_num [P] at hv
      grind
    · intro w
      refine ⟨![0,0,0,w 0,w 0],?_⟩
      rw [hom]
      norm_num [P, Fin.forall_fin_succ]
      simp
  have der0 : finrank ℚ (DerSub (-10)) = 0 := by
    apply proj (m := 4) _ ![]
    · intro v hv h
      rw [der] at hv
      simp [Fin.forall_fin_succ, funext_iff] at h ⊢
      norm_num [P] at hv
      grind
    · intro w
      refine ⟨![0,0,0,0],?_⟩
      rw [der]
      norm_num [P, Fin.forall_fin_succ]
      simp
  have hom1 : finrank ℚ (HomSub (-9)) = 1 := by
    apply proj (m := 5) _ ![3]
    · intro v hv h
      rw [hom] at hv
      simp [Fin.forall_fin_succ, funext_iff] at h ⊢
      norm_num [P] at hv
      grind
    · intro w
      refine ⟨![0,0,0,w 0,w 0],?_⟩
      rw [hom]
      norm_num [P, Fin.forall_fin_succ]
      simp
  have der1 : finrank ℚ (DerSub (-9)) = 0 := by
    apply proj (m := 4) _ ![]
    · intro v hv h
      rw [der] at hv
      simp [Fin.forall_fin_succ, funext_iff] at h ⊢
      norm_num [P] at hv
      grind
    · intro w
      refine ⟨![0,0,0,0],?_⟩
      rw [der]
      norm_num [P, Fin.forall_fin_succ]
      simp
  have hom2 : finrank ℚ (HomSub (-8)) = 2 := by
    apply proj (m := 5) _ ![2,3]
    · intro v hv h
      rw [hom] at hv
      simp [Fin.forall_fin_succ, funext_iff] at h ⊢
      norm_num [P] at hv
      grind
    · intro w
      refine ⟨![0,w 0,w 0,w 1,w 0+w 1],?_⟩
      rw [hom]
      norm_num [P, Fin.forall_fin_succ]
      simp
  have der2 : finrank ℚ (DerSub (-8)) = 1 := by
    apply proj (m := 4) _ ![3]
    · intro v hv h
      rw [der] at hv
      simp [Fin.forall_fin_succ, funext_iff] at h ⊢
      norm_num [P] at hv
      grind
    · intro w
      refine ⟨![0,0,0,w 0],?_⟩
      rw [der]
      norm_num [P, Fin.forall_fin_succ]
      simp
  have hom3 : finrank ℚ (HomSub (-7)) = 2 := by
    apply proj (m := 5) _ ![0,2]
    · intro v hv h
      rw [hom] at hv
      simp [Fin.forall_fin_succ, funext_iff] at h ⊢
      norm_num [P] at hv
      grind
    · intro w
      refine ⟨![w 0,w 0+w 1,w 1,-(w 0+w 1),0],?_⟩
      rw [hom]
      norm_num [P, Fin.forall_fin_succ]
      simp
  have der3 : finrank ℚ (DerSub (-7)) = 1 := by
    apply proj (m := 4) _ ![2]
    · intro v hv h
      rw [der] at hv
      simp [Fin.forall_fin_succ, funext_iff] at h ⊢
      norm_num [P] at hv
      grind
    · intro w
      refine ⟨![0,0,w 0,0],?_⟩
      rw [der]
      norm_num [P, Fin.forall_fin_succ]
      simp
  have hom4 : finrank ℚ (HomSub (-6)) = 2 := by
    apply proj (m := 5) _ ![0,2]
    · intro v hv h
      rw [hom] at hv
      simp [Fin.forall_fin_succ, funext_iff] at h ⊢
      norm_num [P] at hv
      grind
    · intro w
      refine ⟨![w 0,w 0+w 1,w 1,0,w 0+w 1],?_⟩
      rw [hom]
      norm_num [P, Fin.forall_fin_succ]
      simp
  have der4 : finrank ℚ (DerSub (-6)) = 1 := by
    apply proj (m := 4) _ ![1]
    · intro v hv h
      rw [der] at hv
      simp [Fin.forall_fin_succ, funext_iff] at h ⊢
      norm_num [P] at hv
      grind
    · intro w
      refine ⟨![0,w 0,0,0],?_⟩
      rw [der]
      norm_num [P, Fin.forall_fin_succ]
      simp
  have hom5 : finrank ℚ (HomSub (-5)) = 2 := by
    apply proj (m := 5) _ ![0,3]
    · intro v hv h
      rw [hom] at hv
      simp [Fin.forall_fin_succ, funext_iff] at h ⊢
      norm_num [P] at hv
      grind
    · intro w
      refine ⟨![w 0,w 0,0,w 1,w 0+w 1],?_⟩
      rw [hom]
      norm_num [P, Fin.forall_fin_succ]
      simp
  have der5 : finrank ℚ (DerSub (-5)) = 1 := by
    apply proj (m := 4) _ ![0]
    · intro v hv h
      rw [der] at hv
      simp [Fin.forall_fin_succ, funext_iff] at h ⊢
      norm_num [P] at hv
      grind
    · intro w
      refine ⟨![w 0,0,0,0],?_⟩
      rw [der]
      norm_num [P, Fin.forall_fin_succ]
      simp
  have hom6 : finrank ℚ (HomSub (-4)) = 2 := by
    apply proj (m := 5) _ ![0,3]
    · intro v hv h
      rw [hom] at hv
      simp [Fin.forall_fin_succ, funext_iff] at h ⊢
      norm_num [P] at hv
      grind
    · intro w
      refine ⟨![w 0,0,-w 0,w 1,w 1],?_⟩
      rw [hom]
      norm_num [P, Fin.forall_fin_succ]
      simp
  have der6 : finrank ℚ (DerSub (-4)) = 0 := by
    apply proj (m := 4) _ ![]
    · intro v hv h
      rw [der] at hv
      simp [Fin.forall_fin_succ, funext_iff] at h ⊢
      norm_num [P] at hv
      grind
    · intro w
      refine ⟨![0,0,0,0],?_⟩
      rw [der]
      norm_num [P, Fin.forall_fin_succ]
      simp
  have hom7 : finrank ℚ (HomSub (-3)) = 2 := by
    apply proj (m := 5) _ ![2,3]
    · intro v hv h
      rw [hom] at hv
      simp [Fin.forall_fin_succ, funext_iff] at h ⊢
      norm_num [P] at hv
      grind
    · intro w
      refine ⟨![0,w 0,w 0,w 1,w 0+w 1],?_⟩
      rw [hom]
      norm_num [P, Fin.forall_fin_succ]
      simp
  have der7 : finrank ℚ (DerSub (-3)) = 1 := by
    apply proj (m := 4) _ ![3]
    · intro v hv h
      rw [der] at hv
      simp [Fin.forall_fin_succ, funext_iff] at h ⊢
      norm_num [P] at hv
      grind
    · intro w
      refine ⟨![0,0,0,w 0],?_⟩
      rw [der]
      norm_num [P, Fin.forall_fin_succ]
      simp
  have hom8 : finrank ℚ (HomSub (-2)) = 3 := by
    apply proj (m := 5) _ ![0,2,3]
    · intro v hv h
      rw [hom] at hv
      simp [Fin.forall_fin_succ, funext_iff] at h ⊢
      norm_num [P] at hv
      grind
    · intro w
      refine ⟨![w 0,w 0+w 1,w 1,w 2,w 0+w 1+w 2],?_⟩
      rw [hom]
      norm_num [P, Fin.forall_fin_succ]
      simp
  have der8 : finrank ℚ (DerSub (-2)) = 2 := by
    apply proj (m := 4) _ ![2,3]
    · intro v hv h
      rw [der] at hv
      simp [Fin.forall_fin_succ, funext_iff] at h ⊢
      norm_num [P] at hv
      grind
    · intro w
      refine ⟨![0,0,w 0,w 1],?_⟩
      rw [der]
      norm_num [P, Fin.forall_fin_succ]
      simp
  have total : (∑ k ∈ Finset.range 9, finrank ℚ (T1Space ((k : ℤ) - 10))) = 10 := by
    have h0 := dim (-10)
    rw [jr _ (by decide),der0,hom0] at h0
    have h1 := dim (-9)
    rw [jr _ (by decide),der1,hom1] at h1
    have h2 := dim (-8)
    rw [jr _ (by decide),der2,hom2] at h2
    have h3 := dim (-7)
    rw [jr _ (by decide),der3,hom3] at h3
    have h4 := dim (-6)
    rw [jr _ (by decide),der4,hom4] at h4
    have h5 := dim (-5)
    rw [jr _ (by decide),der5,hom5] at h5
    have h6 := dim (-4)
    rw [jr _ (by decide),der6,hom6] at h6
    have h7 := dim (-3)
    rw [jr _ (by decide),der7,hom7] at h7
    have h8 := dim (-2)
    rw [jr _ (by decide),der8,hom8] at h8
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    change finrank ℚ (T1Space (-10)) +
      finrank ℚ (T1Space (-9)) +
      finrank ℚ (T1Space (-8)) +
      finrank ℚ (T1Space (-7)) +
      finrank ℚ (T1Space (-6)) +
      finrank ℚ (T1Space (-5)) +
      finrank ℚ (T1Space (-4)) +
      finrank ℚ (T1Space (-3)) +
      finrank ℚ (T1Space (-2)) = 10
    omega
  clear hom der J dim jr proj hom0 der0 hom1 der1 hom2 der2 hom3 der3 hom4 der4 hom5 der5 hom6 der6 hom7 der7 hom8 der8
  refine ⟨⟨sg,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,inc,outside,total⟩,?_⟩
  · intro n hn
    rw [sg,sg]
    omega
  · refine ⟨{1,2,3,4,9},by decide,fun n => ?_⟩
    simp [sg]
    omega
  · apply Matrix.ext
    intro i j
    change beMatrix j i = -(beMatrix i j)
    fin_cases i <;> fin_cases j <;> simp [beMatrix]
  · funext i
    fin_cases i <;> simp [beMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      curveGens] <;> ring
  · apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    fin_cases i <;> fin_cases j <;> simp [syzMat,jacMat,Fin.sum_univ_succ] <;> norm_num
  · refine ⟨{0,2,3,4,5},by decide,fun n => ?_⟩
    simp [Fin.forall_fin_succ,sg]
    omega
  · intro a b c l g hg hc hl he
    rw [total] at hl
    omega
