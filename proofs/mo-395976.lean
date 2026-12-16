import OMAStatements.S_mo_395976
import Mathlib

/-!
Left translation permutes the norm summands. Pairing with curves turns
the norm into a multiple, and interior uniqueness forces fixed representatives.
-/

open OMA.S_mo_395976 in
theorem OMA.solution : type_of% @OMA.S_mo_395976.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro D
    have nz (σ L) (h : NumZero D L) : NumZero D (D.actPic σ L) := by
      intro C
      have e := D.pair_galois σ L (D.actCurve (D.Γ.inv σ) C)
      rw [← D.actCurve_mul, D.Γ.mul_right_inv, D.actCurve_one, h] at e
      exact e
    have norm (L σ) : D.actPic σ (galoisNorm D L) = galoisNorm D L := by
      have z : D.actPic σ D.PicK.zero = D.PicK.zero := by
        calc
          _ = D.actPic σ (D.PicK.add (D.PicK.neg D.PicK.zero) D.PicK.zero) :=
            congrArg _ (D.PicK.add_left_neg _).symm
          _ = _ := by rw [D.actPic_add, D.actPic_neg, D.PicK.add_left_neg]
      have act (l : List D.Γ.G) :
          D.actPic σ (listSum D.PicK (l.map fun t => D.actPic t L)) =
          listSum D.PicK ((l.map (D.Γ.mul σ)).map fun t => D.actPic t L) := by
        induction l with
        | nil => exact z
        | cons a l ih => simp only [List.map_cons, listSum, D.actPic_add, ih, D.actPic_mul]
      have inj : Function.Injective (D.Γ.mul σ) := by
        intro a b e
        have h := congrArg (D.Γ.mul (D.Γ.inv σ)) e
        simpa only [← D.Γ.mul_assoc, D.Γ.mul_left_inv, D.Γ.one_mul] using h
      have p : (D.Γ.elems.map (D.Γ.mul σ)).Perm D.Γ.elems := by
        apply (List.perm_ext_iff_of_nodup (D.Γ.elems_nodup.map inj) D.Γ.elems_nodup).mpr
        intro a
        exact ⟨fun _ => D.Γ.elems_complete _, fun _ => List.mem_map.mpr
          ⟨D.Γ.mul (D.Γ.inv σ) a,D.Γ.elems_complete _,by
            rw [← D.Γ.mul_assoc, D.Γ.mul_right_inv, D.Γ.one_mul]⟩⟩
      have perm {l r : List D.PicK.Carrier} (h : l.Perm r) :
          listSum D.PicK l = listSum D.PicK r := by
        induction h with
        | nil => rfl
        | cons _ _ ih => rw [listSum, listSum, ih]
        | swap a b l =>
          simp only [listSum, ← D.PicK.add_assoc, D.PicK.add_comm b a]
        | trans _ _ ih ik => exact ih.trans ik
      unfold galoisNorm
      rw [act]
      exact perm (p.map _)
    have num (L) (h : ∀ σ, NumEq D (D.actPic σ L) L) :
        NumEq D (galoisNorm D L) (nsmul D.PicK D.Γ.elems.length L) := by
      intro C
      rw [D.pair_add_left, D.pair_neg_left, ← sub_eq_add_neg, sub_eq_zero]
      unfold galoisNorm
      generalize D.Γ.elems = l
      induction l with
      | nil => rfl
      | cons a l ih =>
        have e := h a C
        rw [D.pair_add_left, D.pair_neg_left] at e
        rw [List.map_cons, listSum, List.length_cons, nsmul, D.pair_add_left, D.pair_add_left, ih]
        omega
    refine ⟨nz, ?_, norm, num, ?_⟩
    · intro σ a b h
      have k := nz σ _ h
      rw [D.actPic_add, D.actPic_neg] at k
      exact k
    · intro P C f g p hp hf
      refine ⟨fun m h c => (hp m c).trans (h _), ?_⟩
      intro L h
      obtain ⟨m,e⟩ := hf _ (norm L)
      exact ⟨m,by rw [e]; exact num L h⟩
  · intro σ c
    cases σ <;> exact Int.zero_mul c
  · rintro ⟨⟨a,b⟩,h,k⟩
    have e := congrArg Prod.snd (h true)
    change a - b = b at e
    have t := k (1 : Int)
    change (a + -1) * 1 = 0 at t
    omega
  · intro A P I h hi
    refine ⟨?_, fun g x hx _ hy => h.2.2 g x hx hy⟩
    rintro z hz ⟨g,w,hw,rfl⟩
    have eq (σ) : A.actGCone (A.gMul (A.gInv g) (A.actGammaG σ g)) (A.actGammaCone σ w) = w := by
      rw [A.actGCone_mul, ← A.compat, hz, ← A.actGCone_mul, A.gMul_left_inv, A.actGCone_one]
    have one (σ) := h.2.2 (A.gMul (A.gInv g) (A.actGammaG σ g)) _ (hi σ w hw) (by rw [eq]; exact hw)
    refine ⟨g,w,?_,hw,?_,rfl⟩
    · intro σ
      have e := (one σ).trans (A.gMul_left_inv g).symm
      have t := congrArg (A.gMul (A.gInv (A.gInv g))) e
      rw [← A.gMul_assoc, ← A.gMul_assoc, A.gMul_left_inv, A.gOne_mul, A.gOne_mul] at t
      exact t
    · intro σ
      have t := eq σ
      rw [one, A.actGCone_one] at t
      exact t
  · exact fun _ h => h
  · rintro ⟨a,b⟩
    let n : Int := (a-b-1)/4
    refine ⟨n,(a-2*n,b+2*n),?_,?_⟩
    · unfold nonInvPi
      dsimp only [n]
      omega
    · change (a-2*n+2*n,b+2*n-2*n) = (a,b)
      simp
  · intro g x hx hy
    change Int at g
    change Int × Int at x
    change nonInvPi (x.1+2*g,x.2-2*g) at hy
    unfold nonInvPi at hx hy
    change g = 0
    dsimp only at hy
    omega
  · exact ⟨((0 : Int),(0 : Int)),by intro σ; cases σ <;> rfl⟩
  · intro g h
    change Int at g
    have e := h true
    change -g = g at e
    change g = 0
    omega
  · rintro ⟨⟨a,b⟩,h,k⟩
    have e := congrArg Prod.fst (k true)
    change b = a at e
    change 1 ≤ a-b ∧ a-b ≤ 4 at h
    omega
  · rintro ⟨a,b⟩
    simp [tildeAct]
  · rintro ⟨a,b⟩ ⟨c,d⟩
    have p : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have q : c % 2 = 0 ∨ c % 2 = 1 := by omega
    simp only [tildeMul, tildeAct, ↓reduceIte]
    rw [Int.add_emod a c 2]
    rcases p with p | p <;> rcases q with q | q <;> rw [p,q] <;> cases b <;> cases d <;> rfl
  · intro σ p
    cases σ <;> rfl
  · rintro ⟨b,h⟩
    cases b <;> contradiction
  · intro n
    refine ⟨n - n%2,false,?_,by omega⟩
    have h : (n - n%2)%2 = 0 := by omega
    simp [tildeAct,h]
