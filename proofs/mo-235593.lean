import OMAStatements.S_mo_235593
import Mathlib

/-!
The evaluation map simply reverses the centralizer equation.
Commuting with one nonscalar diagonal forces both off-diagonal entries to vanish.
Count contributions to the Thom sum one summand at a time.
-/

open OMA.S_mo_235593 in
theorem OMA.solution : type_of% @OMA.S_mo_235593.main := by
  refine ⟨?_, ⟨?_, ⟨2, by decide, by decide⟩⟩, ?_⟩
  · intro H G ρ
    refine ⟨⟨?_, ?_, fun Y => ⟨PUnit.unit, Y.2⟩⟩, fun _ _ => rfl,
      ⟨⟨⟨fun c => ⟨c.1, fun h => (c.2 h).symm⟩, fun _ _ => rfl⟩,
         ⟨fun c => ⟨c.1, fun h => (c.2 h).symm⟩, fun _ _ => rfl⟩,
         fun _ => rfl, fun _ => rfl⟩⟩, ?_⟩
    · intro X Y f g h
      exact Subtype.ext (congrArg (fun t : (mapGpd H G).Hom ρ ρ => t.1) h)
    · intro X Y k
      exact ⟨⟨k.1, fun h => (k.2 h).symm⟩, rfl⟩
    · intro φ ψ
      exact ⟨fun ⟨x⟩ => ⟨x.1, x.2⟩, fun ⟨x, h⟩ => ⟨⟨x, h⟩⟩⟩
  · rintro K F ⟨u, hu, hn⟩
    have hzero_mul : ∀ x : K, F.mul F.zero x = F.zero := fun x => by
      have h1 : F.mul F.zero x = F.mul x F.zero := F.mul_comm F.zero x
      have h2 : F.add (F.mul x F.zero) (F.mul x F.zero) = F.add (F.mul x F.zero) F.zero := by
        rw [← F.left_distrib, F.zero_add, F.add_comm _ F.zero, F.zero_add]
      have h3 := congrArg (F.add (F.neg (F.mul x F.zero))) h2
      rw [← F.add_assoc, ← F.add_assoc, F.add_comm (F.neg _), F.add_neg, F.zero_add, F.zero_add] at h3
      exact h1.trans h3
    have hmul_zero : ∀ x : K, F.mul x F.zero = F.zero := fun x => (F.mul_comm x F.zero).trans (hzero_mul x)
    have hadd_zero : ∀ x : K, F.add x F.zero = x := fun x => (F.add_comm x F.zero).trans (F.zero_add x)
    have hmul_one : ∀ x : K, F.mul x F.one = x := fun x => (F.mul_comm x F.one).trans (F.one_mul x)
    have hright_distrib : ∀ x y z : K, F.mul (F.add x y) z = F.add (F.mul x z) (F.mul y z) := fun x y z => by
      rw [F.mul_comm, F.left_distrib, F.mul_comm z x, F.mul_comm z y]
    have hmat_assoc : ∀ A B C : Mat2 K, mat2Mul F (mat2Mul F A B) C = mat2Mul F A (mat2Mul F B C) := fun A B C => by
      have entry : ∀ p q r s t u v w : K,
          F.add (F.mul (F.add (F.mul p q) (F.mul r s)) t) (F.mul (F.add (F.mul p u) (F.mul r v)) w) =
          F.add (F.mul p (F.add (F.mul q t) (F.mul u w))) (F.mul r (F.add (F.mul s t) (F.mul v w))) := by
        intro p q r s t u v w
        rw [hright_distrib, hright_distrib, F.left_distrib, F.left_distrib,
            F.mul_assoc, F.mul_assoc, F.mul_assoc, F.mul_assoc,
            F.add_assoc, F.add_assoc]
        congr 1
        rw [← F.add_assoc (F.mul r (F.mul s t)), F.add_comm (F.mul r (F.mul s t)),
            F.add_assoc]
      cases A; cases B; cases C
      dsimp only [mat2Mul]
      exact congr (congr (congr (congrArg Mat2.mk (entry _ _ _ _ _ _ _ _)) (entry _ _ _ _ _ _ _ _))
        (entry _ _ _ _ _ _ _ _)) (entry _ _ _ _ _ _ _ _)
    have hmat_one_mul : ∀ A : Mat2 K, mat2Mul F (mat2One F) A = A := fun A => by
      cases A
      dsimp only [mat2Mul, mat2One]
      rw [F.one_mul, F.one_mul, F.one_mul, F.one_mul,
          hzero_mul, hzero_mul, hzero_mul, hzero_mul,
          hadd_zero, hadd_zero, F.zero_add, F.zero_add]
    have hmat_mul_one : ∀ A : Mat2 K, mat2Mul F A (mat2One F) = A := fun A => by
      cases A
      dsimp only [mat2Mul, mat2One]
      rw [hmul_one, hmul_one, hmul_one, hmul_one,
          hmul_zero, hmul_zero, hmul_zero, hmul_zero,
          hadd_zero, hadd_zero, F.zero_add, F.zero_add]
    have hgl2_ext : ∀ {x y : GL2Elem F}, x.mat = y.mat → x = y := fun {x y} hm => by
      have hi : x.invMat = y.invMat := by
        calc x.invMat = mat2Mul F x.invMat (mat2One F) := (hmat_mul_one x.invMat).symm
          _ = mat2Mul F x.invMat (mat2Mul F y.mat y.invMat) := by rw [y.mul_inv_eq]
          _ = mat2Mul F (mat2Mul F x.invMat x.mat) y.invMat := by rw [← hmat_assoc, ← hm]
          _ = mat2Mul F (mat2One F) y.invMat := by rw [x.inv_mul_eq]
          _ = y.invMat := hmat_one_mul y.invMat
      cases x; cases y; dsimp only at hm hi; subst hm; subst hi; rfl
    have fixzero (x : K) (e : F.mul u x = x) : x = F.zero := by
      by_contra hx
      apply hn
      calc
        u = F.mul u (F.mul x (F.inv x)) := by rw [F.mul_inv x hx, hmul_one]
        _ = F.one := by rw [← F.mul_assoc, e, F.mul_inv x hx]
    let C := centralizerGrp (diagIncl F)
    let P := prodGrp (unitGrp F) (unitGrp F)
    let D (a b : K) : Mat2 K := ⟨a, F.zero, F.zero, b⟩
    have dm (a b c d : K) : mat2Mul F (D a b) (D c d) = D (F.mul a c) (F.mul b d) := by
      simp only [D, mat2Mul, hmul_zero, hzero_mul, hadd_zero, F.zero_add]
    have form (x : C.Car) : x.1.mat = D x.1.mat.a x.1.mat.d := by
      have e := congrArg GL2Elem.mat (x.2 ⟨u, hu⟩)
      change mat2Mul F x.1.mat (D u F.one) = mat2Mul F (D u F.one) x.1.mat at e
      have b := congrArg Mat2.b e
      have c := congrArg Mat2.c e
      dsimp only [D, mat2Mul] at b c
      rw [hmul_zero, F.zero_add, hmul_one, hzero_mul, hadd_zero] at b
      rw [hmul_zero, hadd_zero, hzero_mul, F.zero_add, F.one_mul, F.mul_comm] at c
      exact congrArg₂ (fun i j => Mat2.mk x.1.mat.a i j x.1.mat.d)
        (fixzero _ b.symm) (fixzero _ c)
    have nz (x : C.Car) : x.1.mat.a ≠ F.zero ∧ x.1.mat.d ≠ F.zero := by
      have h := x.1.mul_inv_eq
      rw [form x] at h
      constructor
      · intro e
        have ha := congrArg Mat2.a h
        dsimp only [mat2Mul, mat2One, D] at ha
        rw [e, hzero_mul, hzero_mul, F.zero_add] at ha
        exact F.zero_ne_one ha
      · intro e
        have hd := congrArg Mat2.d h
        dsimp only [mat2Mul, mat2One, D] at hd
        rw [e, hzero_mul, hzero_mul, F.zero_add] at hd
        exact F.zero_ne_one hd
    let f : C.Car → P.Car := fun x => (⟨x.1.mat.a, (nz x).1⟩, ⟨x.1.mat.d, (nz x).2⟩)
    have inj : Function.Injective f := by
      intro x y h
      apply Subtype.ext
      apply hgl2_ext
      exact (form x).trans ((congrArg (fun p : P.Car => D p.1.1 p.2.1) h).trans (form y).symm)
    have mul (x y : C.Car) : f (C.mul x y) = P.mul (f x) (f y) := by
      have e : mat2Mul F x.1.mat y.1.mat =
          D (F.mul x.1.mat.a y.1.mat.a) (F.mul x.1.mat.d y.1.mat.d) :=
        (congrArg₂ (mat2Mul F) (form x) (form y)).trans (dm _ _ _ _)
      exact Prod.ext (Subtype.ext (congrArg Mat2.a e)) (Subtype.ext (congrArg Mat2.d e))
    have sur : Function.Surjective f := by
      rintro ⟨a,b⟩
      let m : GL2Elem F := ⟨D a.1 b.1, D (F.inv a.1) (F.inv b.1), by
        rw [dm, F.mul_inv _ a.2, F.mul_inv _ b.2]
        rfl, by
        rw [dm, F.mul_comm (F.inv _), F.mul_comm (F.inv _), F.mul_inv _ a.2, F.mul_inv _ b.2]
        rfl⟩
      refine ⟨⟨m, ?_⟩, rfl⟩
      intro z
      apply hgl2_ext
      change mat2Mul F (D a.1 b.1) (D z.1 F.one) = mat2Mul F (D z.1 F.one) (D a.1 b.1)
      rw [dm, dm, F.mul_comm a.1, F.mul_comm b.1]
    have ab : IsAbelian C := by
      intro x y
      apply inj
      rw [mul, mul]
      exact Prod.ext (Subtype.ext (F.mul_comm _ _)) (Subtype.ext (F.mul_comm _ _))
    let T := centralizerGrp (trivIncl F)
    let g : (gl2Grp F).Car → T.Car := fun x =>
      ⟨x, fun _ => ((gl2Grp F).mul_one x).trans ((gl2Grp F).one_mul x).symm⟩
    have na : ¬ IsAbelian T := by
      intro h
      let s : Mat2 K := ⟨F.zero, F.one, F.one, F.zero⟩
      have ss : mat2Mul F s s = mat2One F := by
        simp only [s, mat2Mul, mat2One, hzero_mul, F.one_mul, F.zero_add, hadd_zero]
      have e := congrArg (fun x : T.Car => x.1.mat.b)
        (h (g ⟨s,s,ss,ss⟩) (g ((diagIncl F).fn ⟨u,hu⟩)))
      change (mat2Mul F s (D u F.one)).b = (mat2Mul F (D u F.one) s).b at e
      dsimp only [s, D, mat2Mul] at e
      rw [hzero_mul, F.zero_add, F.one_mul, hmul_one, hadd_zero] at e
      exact hn e.symm
    choose j hj using sur
    refine ⟨⟨⟨⟨f,mul⟩, ⟨j, ?_⟩, fun x => inj (hj _), hj⟩⟩, ab,
      ⟨⟨⟨fun x => x.1, fun _ _ => rfl⟩, ⟨g, fun _ _ => rfl⟩,
        fun _ => rfl, fun _ => rfl⟩⟩, na, ?_⟩
    · intro x y
      apply inj
      rw [hj, mul, hj, hj]
    · rintro ⟨i⟩
      apply na
      intro x y
      have e := congrArg i.toHom.fn (ab (i.invHom.fn x) (i.invHom.fn y))
      rw [i.toHom.map_mul, i.toHom.map_mul, i.right_inv, i.right_inv] at e
      exact e
  · have odd (ns : List Nat) (d : Nat) (hd : d % 2 = 1) : thomDim ns d = 0 := by
      induction ns with
      | nil => rfl
      | cons n ns ih =>
        rw [thomDim, ih, Nat.add_zero]
        unfold thomSingleDim bs1CohDim
        split_ifs <;> omega
    have even (ns : List Nat) (m : Nat) (hm : 1 ≤ m) : thomDim ns (2*m) = countGe m ns := by
      induction ns with
      | nil => rfl
      | cons n ns ih =>
        rw [thomDim, countGe, ih]
        unfold thomSingleDim bs1CohDim
        split_ifs <;> omega
    refine ⟨odd, even, ?_, by decide, by decide, by decide, by decide, ?_⟩
    · have total (ns : List Nat) (m : Nat) (h : maxList ns ≤ m) :
          sumPos (thomDim ns) (2*m) = sumList ns := by
        induction ns generalizing m with
        | nil =>
          induction m with
          | zero => rfl
          | succ m ih =>
            rw [Nat.mul_succ, sumPos, sumPos, thomDim, thomDim, ih (Nat.zero_le _)]
            rfl
        | cons n ns ih =>
          rw [maxList, max_le_iff] at h
          have aux (k : Nat) : sumPos (thomDim (n :: ns)) (2*k) =
              min k n + sumPos (thomDim ns) (2*k) := by
            induction k with
            | zero => rfl
            | succ k hk =>
              have step : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
              rw [Nat.mul_succ, sumPos, sumPos, hk, odd (n :: ns) (2*k+1) (by omega),
                sumPos, sumPos, odd ns (2*k+1) (by omega),
                step, even (n :: ns) (k+1) (by omega), even ns (k+1) (by omega), countGe]
              split <;> omega
          rw [aux, ih m h.2, min_eq_right h.1, sumList]
      exact fun ns => total ns _ le_rfl
    · intro e
      have h := congrFun e 4
      exact (by decide : thomDim [1,2] 4 ≠ emDim [1,1] 4) h
