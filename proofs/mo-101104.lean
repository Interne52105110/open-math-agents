import OMAStatements.S_mo_101104
import Mathlib

/-!
The cocycle identity gives associativity and the matrix product law.
Only one intermediate group element contributes. Extend by linearity
on both lists and test splitting on the square of the glide.
-/

open OMA.S_mo_101104 in
theorem OMA.solution : type_of% @OMA.S_mo_101104.main := by
  have az (L : Lattice) (x) : L.add x L.zero = x := by rw [L.add_comm, L.zero_add]
  have swap (L : Lattice) (x y z) : L.add x (L.add y z) = L.add y (L.add x z) := by
    rw [← L.add_assoc, L.add_comm x y, L.add_assoc]
  have cancel (G : FinGroup) (x y z) (e : G.mul x z = G.mul y z) : x = y := by
    have := congrArg (fun t => G.mul t (G.inv z)) e
    simpa only [G.mul_assoc, G.mul_inv, G.mul_one] using this
  have inv (G : FinGroup) (x y) : G.inv (G.mul x y) = G.mul (G.inv y) (G.inv x) := by
    apply cancel G _ _ (G.mul x y)
    rw [G.inv_mul, G.mul_assoc, ← G.mul_assoc (G.inv x), G.inv_mul, G.one_mul, G.inv_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D
    have a (x y z) : crystMul D (crystMul D x y) z = crystMul D x (crystMul D y z) := by
      apply Prod.ext
      · simp only [crystMul, D.act_add, D.act_mul, D.L.add_assoc]
        rw [swap D.L (D.cocycle x.2 y.2), D.cocycle_id, D.L.add_comm (D.cocycle x.2 y.2)]
      · exact D.G.mul_assoc _ _ _
    have o (x : CrystElem D) : crystMul D (crystOne D) x = x ∧ crystMul D x (crystOne D) = x := by
      simp [crystMul, crystOne, D.act_one, D.act_zero, D.cocycle_one_left, D.cocycle_one_right,
        D.L.zero_add, az, D.G.one_mul, D.G.mul_one]
    have l (x : CrystElem D) : crystMul D (crystInv D x) x = crystOne D := by
      simp only [crystMul, crystInv, crystOne, D.G.inv_mul, Prod.mk.injEq, and_true]
      rw [D.L.add_assoc, D.L.add_assoc, swap D.L (D.L.neg (D.cocycle _ _)),
        D.L.add_comm (D.L.neg (D.cocycle _ _)), D.L.add_neg, az, D.L.add_comm, D.L.add_neg]
    have r (x) : crystMul D x (crystInv D x) = crystOne D := by
      calc
        _ = crystMul D (crystOne D) (crystMul D x (crystInv D x)) := (o _).1.symm
        _ = _ := by rw [← l (crystInv D x), a, ← a (crystInv D x), l, (o _).1, l]
    refine ⟨a, o, fun x => ⟨l x,r x⟩, ?_, ?_, ?_⟩
    · intro u v
      simp [crystEmbed, crystMul, D.act_one, D.cocycle_one_left, az, D.G.one_mul]
    · intro x u
      have e : crystMul D x (crystEmbed D u) = crystMul D (crystEmbed D (D.act x.2 u)) x := by
        simp [crystMul, crystEmbed, D.act_one, D.cocycle_one_left, D.cocycle_one_right,
          az, D.G.one_mul, D.G.mul_one, D.L.add_comm]
      rw [e, a, r, (o _).2]
    · rintro ⟨u,g⟩
      simp [crystProj, crystEmbed]
  · intro D R χ
    refine ⟨fun g u v => by rw [charActVal, D.act_add, χ.val_add]; rfl,
      fun g h v => by rw [charActVal, inv, D.act_mul]; rfl, ?_, ?_, ?_⟩
    · intro v
      have e : D.G.inv D.G.one = D.G.one := by
        simpa only [D.G.mul_one] using D.G.inv_mul D.G.one
      rw [charActVal, e, D.act_one]
    · intro g
      simp [mackeyCocycle, D.cocycle_one_left, D.cocycle_one_right, χ.val_zero]
    · intro g h k H
      have e : D.G.inv (D.G.inv g) = g := by
        apply cancel D.G _ _ (D.G.inv g)
        rw [D.G.inv_mul, D.G.mul_inv]
      unfold charActVal at H
      rw [e] at H
      unfold mackeyCocycle
      rw [← H (D.cocycle h k), ← χ.val_add, D.cocycle_id, χ.val_add]
  · intro D R χ
    let _ : Add R.Carrier := ⟨R.add⟩
    let _ : Mul R.Carrier := ⟨R.mul⟩
    let _ : Neg R.Carrier := ⟨R.neg⟩
    let _ : Zero R.Carrier := ⟨R.zero⟩
    let _ : One R.Carrier := ⟨R.one⟩
    let _ : CommRing R.Carrier := CommRing.ofMinimalAxioms R.add_assoc R.zero_add
      (fun x => by change R.add (R.neg x) x = R.zero; rw [R.add_comm, R.add_neg])
      R.mul_assoc R.mul_comm R.one_mul R.left_distrib
    let _ : DecidableEq D.G.Carrier := D.G.decEq
    have cons {α : Type} (x : α) (xs : List α) (f : α → R.Carrier) :
        sumList R (x :: xs) f = f x + sumList R xs f := by
      have aux (ys : List α) (b : R.Carrier) :
          ys.foldl (fun a y => a + f y) b = b + sumList R ys f := by
        unfold sumList
        change ys.foldl (fun a y => a + f y) b = b + ys.foldl (fun a y => a + f y) 0
        induction ys generalizing b with
        | nil => simp
        | cons y ys ih => simp only [List.foldl_cons, zero_add]; rw [ih (b + f y), ih (f y), add_assoc]
      change xs.foldl (fun a y => a + f y) (0 + f x) = _
      rw [zero_add, aux]
    have nil {α : Type} (f : α → R.Carrier) : sumList R [] f = 0 := rfl
    have single (f : D.G.Carrier → R.Carrier) (k) (hf : ∀ i, i ≠ k → f i = 0) :
        sumList R D.G.elems f = f k := by
      have aux (xs : List D.G.Carrier) (h : xs.Nodup) :
          sumList R xs f = if k ∈ xs then f k else 0 := by
        induction xs with
        | nil => simp [nil]
        | cons x xs ih =>
          obtain ⟨hx,ht⟩ := List.nodup_cons.mp h
          rw [cons, ih ht]
          by_cases e : x = k
          · subst x; simp [hx]
          · simp [hf x e, Ne.symm e]
      rw [aux _ D.G.nodup, if_pos (D.G.complete k)]
    have product (x y i j) :
        inducedMat D R χ (crystMul D x y) i j =
        matMul D R (inducedMat D R χ x) (inducedMat D R χ y) i j := by
      unfold matMul
      rw [single _ (D.G.mul y.2 j)]
      · simp only [inducedMat, crystMul, D.G.mul_assoc, if_true]
        by_cases e : i = D.G.mul x.2 (D.G.mul y.2 j)
        · rw [if_pos e, if_pos e]
          have t (v) : D.act (D.G.inv (D.G.mul y.2 j)) v = D.act (D.G.inv i) (D.act x.2 v) := by
            rw [e, inv D.G x.2, ← D.act_mul, D.G.mul_assoc, D.G.inv_mul, D.G.mul_one]
          rw [t, ← χ.val_add, ← D.act_add]
          apply congrArg χ.val
          apply congrArg (D.act (D.G.inv i))
          rw [D.act_add, D.L.add_assoc, D.L.add_assoc, D.L.add_assoc,
            D.L.add_comm (D.cocycle x.2 y.2), swap D.L (D.cocycle x.2 (D.G.mul y.2 j)),
            ← D.cocycle_id, D.L.add_comm (D.cocycle x.2 (D.G.mul y.2 j))]
        · rw [if_neg e, if_neg e]; exact (zero_mul _).symm
      · intro k hk
        change _ * inducedMat D R χ y k j = (0 : R.Carrier)
        simp only [inducedMat, if_neg hk]
        exact mul_zero _
    have lin {α : Type} (xs : List α) (a : R.Carrier) (f g : α → R.Carrier) :
        sumList R xs (fun x => a * f x + g x) = a * sumList R xs f + sumList R xs g := by
      induction xs with
      | nil => simp [nil]
      | cons x xs ih => rw [cons, cons x xs f, cons x xs g, ih]; ring
    have zero {α : Type} (xs : List α) : sumList R xs (fun _ => 0) = 0 := by
      induction xs with
      | nil => rfl
      | cons x xs ih => rw [cons, ih, add_zero]
    have exchange {α β : Type} (xs : List α) (ys : List β) (a : α → R.Carrier)
        (b : β → R.Carrier) (F : α → β → R.Carrier) :
        sumList R xs (fun x => a x * sumList R ys (fun y => b y * F x y)) =
        sumList R ys (fun y => b y * sumList R xs (fun x => a x * F x y)) := by
      induction xs with
      | nil => simp only [nil, mul_zero, zero]
      | cons x xs ih =>
        rw [cons, ih, ← lin]
        apply congrArg (sumList R ys)
        funext y
        rw [cons]; ring
    refine ⟨?_, product, ?_, ?_⟩
    · intro i j
      simp [inducedMat, crystOne, matId, D.G.one_mul, D.cocycle_one_left, D.L.zero_add,
        D.act_zero, χ.val_zero]
    · intro f g i j
      let I := inducedMat D R χ
      have expand (xs : GroupAlg D R) :
          fourierTransform D R χ (convAlg D R xs g) i j =
          sumList R xs (fun x => x.1 * sumList R g (fun y => y.1 * I (crystMul D x.2 y.2) i j)) := by
        induction xs with
        | nil => rfl
        | cons x xs ih =>
          rw [cons]
          rw [← ih]
          have aux (ys rest : GroupAlg D R) :
              fourierTransform D R χ
                (ys.map (fun y => (R.mul x.1 y.1, crystMul D x.2 y.2)) ++ rest) i j =
              x.1 * sumList R ys (fun y => y.1 * I (crystMul D x.2 y.2) i j) +
              fourierTransform D R χ rest i j := by
            unfold fourierTransform
            induction ys with
            | nil => simp [nil]
            | cons y ys hy =>
              rw [List.map_cons, List.cons_append, cons, hy, cons]
              change x.1 * y.1 * I (crystMul D x.2 y.2) i j + _ = _
              ring
          exact aux g (convAlg D R xs g)
      rw [expand]
      let E := D.G.elems
      let F := fun (x : R.Carrier × CrystElem D) k => I x.2 i k
      let H := fun (y : R.Carrier × CrystElem D) k => I y.2 k j
      have ex (x : R.Carrier × CrystElem D) :
          sumList R g (fun y => y.1 * I (crystMul D x.2 y.2) i j) =
          sumList R E (fun k => F x k * sumList R g (fun y => y.1 * H y k)) := by
        unfold I
        simp only [product]
        exact exchange g E Prod.fst (F x) H
      simp only [ex]
      let B := fun k => sumList R g (fun y => y.1 * H y k)
      change sumList R f (fun x => x.1 * sumList R E (fun k => F x k * B k)) =
        sumList R E (fun k => (sumList R f (fun x => x.1 * F x k)) * B k)
      simp only [mul_comm _ (B _)]
      exact exchange f E Prod.fst B F
    · intro f
      unfold matTrace fourierTransform
      apply congrArg (sumList R D.G.elems)
      funext i
      apply congrArg (sumList R f)
      funext t
      obtain ⟨a,x,g⟩ := t
      by_cases hg : g = D.G.one
      · subst g
        simp [inducedMat, D.G.one_mul, D.cocycle_one_left, az, charActVal]
      · have ne : i ≠ D.G.mul g i := fun h =>
          hg (cancel D.G _ _ i (h.symm.trans (D.G.one_mul i).symm))
        simp only [inducedMat, if_neg hg, if_neg ne]
        exact mul_zero _
  · refine ⟨?_, ?_, rfl⟩
    · rintro ⟨s,h,t⟩
      have u : (s true).2 = true := h true
      have v : (s false).2 = false := h false
      have a := congrArg (fun x => x.1.1) (t true true)
      have b := congrArg (fun x => x.1.1) (t false false)
      simp [crystMul, crystPG, grpZ2, latZ2, u, v] at a b
      omega
    · intro g v
      cases g <;> rfl
