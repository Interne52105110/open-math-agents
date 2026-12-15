import OMAStatements.S_mo_293603
import Mathlib

/-!
Remove the left action from the differential and induct on the remaining
bar differential. Test naturality on free modules and on complexes with
a single identity differential. Two matrix units detect scalar matrices.
-/

open OMA.S_mo_293603 in
theorem OMA.solution : type_of% @OMA.S_mo_293603.main := by
  have act (A : Type) [Ring A] (M : Type) [AddCommGroup M] [Module A M]
      (m : M) : ∃ f : A →ₗ[A] M, ∀ a, f a = a • m :=
    ⟨{ toFun := fun a => a • m
       map_add' := fun a b => add_smul a b m
       map_smul' := fun a b => mul_smul a b m }, fun _ => rfl⟩
  have chain (A : Type) [Ring A] (θ : NatEndIdCh A) :
      ∃! z : A, (∀ a : A, a * z = z * a) ∧
        ∀ (X : NonnegChainComplex A) (n : Nat) (x : X.obj n), (θ.app X).f n x = z • x := by
    let D (n : ℕ) : NonnegChainComplex A :=
      { obj := fun _ => A
        addCommGroup := fun _ => inferInstance
        module := fun _ => inferInstance
        d := fun k => if k + 1 = n then LinearMap.id else 0
        d_comp_d := by
          intro k x
          by_cases h : k + 1 = n
          · simp [h]
            rfl
          · simp [h]
            rfl }
    let z (n : ℕ) : A := (θ.app (D n)).f n (1 : A)
    have hz (X : NonnegChainComplex A) (n : ℕ) (x : X.obj n) :
        (θ.app X).f n x = z n • x := by
      let y : ∀ k, X.obj k := fun k => if h : n = k then h ▸ x else 0
      let v : ∀ k, X.obj k := fun k =>
        if k = n then y k else if k + 1 = n then X.d k (y (k + 1)) else 0
      choose f hf using fun k => act A (X.obj k) (v k)
      let φ : ChainMap (D n) X :=
        { f := f
          comm := by
            intro k a
            change f k ((if k + 1 = n then LinearMap.id else (0 : A →ₗ[A] A)) a) =
              X.d k (f (k + 1) a)
            rw [hf, hf, map_smul]
            by_cases h : k + 1 = n
            · simp [v, h, show k ≠ n by omega]
            · simp [v, h]
              split
              · rw [X.d_comp_d]
                exact (smul_zero a).symm
              · simp }
      have he := θ.natural _ _ φ n (1 : A)
      change (θ.app X).f n (f n 1) = f n (z n) at he
      simpa [hf, v, y] using he
    have same (n : ℕ) : z n = z 0 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        have he := (θ.app (D (n+1))).comm n (1 : A)
        rw [hz, hz] at he
        change z n * ((if n + 1 = n + 1 then LinearMap.id else (0 : A →ₗ[A] A)) 1) =
          (if n + 1 = n + 1 then LinearMap.id else (0 : A →ₗ[A] A)) (z (n+1) * 1) at he
        simp at he
        exact he.symm.trans ih
    refine ⟨z 0, ⟨?_, fun X n x => by rw [hz, same]⟩, ?_⟩
    · intro a
      have he := ((θ.app (D 0)).f 0).map_smul a (1 : A)
      rw [hz, hz] at he
      change z 0 * (a * 1) = a * (z 0 * 1) at he
      simpa using he.symm
    · intro a ha
      have he := ha.2 (D 0) 0 (1 : A)
      change z 0 = a * 1 at he
      exact (he.trans (mul_one a)).symm
  have low (A : Type) [Ring A] (f : (Fin 0 → A) → A) (x : Fin 1 → A) :
      hochschildDiff 0 f x = x 0 * f Fin.elim0 - f Fin.elim0 * x 0 := by
    have he (v : Fin 0 → A) : v = Fin.elim0 := Subsingleton.elim _ _
    simp [hochschildDiff, he, sub_eq_add_neg, Fin.last]
  refine ⟨?_, ?_, ?_, ?_, chain, ?_⟩
  · intro A _ n f
    clear act chain
    let C (k : ℕ) := (Fin k → A) → A
    let T (k : ℕ) (g : C k) : C (k+1) := fun x =>
      hochschildDiff k g x - x 0 * g (fun i => x i.succ)
    have add (k : ℕ) (g h : C k) (x : Fin (k+1) → A) :
        T k (fun y => g y - h y) x = T k g x - T k h x := by
      simp only [T, hochschildDiff, mul_sub, sub_mul, smul_sub, Finset.sum_sub_distrib]
      abel
    have mul (k : ℕ) (a : A) (g : C k) (x : Fin (k+1) → A) :
        T k (fun y => a * g y) x = a * T k g x := by
      simp only [T, hochschildDiff, mul_add, mul_sub,
        Finset.mul_sum, mul_smul_comm, mul_assoc]
      abel
    let ins {k : ℕ} (a : A) (x : Fin k → A) : Fin (k+1) → A := Fin.cons a x
    have decomp {k : ℕ} (x : Fin (k+1) → A) :
        x = ins (x 0) (fun i => x i.succ) := by
      funext i
      cases i using Fin.cases <;> simp [ins]
    have recT (k : ℕ) (g : C (k+1)) (a b : A) (x : Fin k → A) :
        T (k+1) g (ins a (ins b x)) =
          -g (ins (a*b) x) - T k (fun y => g (ins a y)) (ins b x) := by
      have h0 : faceMul 0 (ins a (ins b x)) = ins (a*b) x := by
        funext i
        cases i using Fin.cases
        · rfl
        · rename_i i
          simp only [faceMul, Fin.val_succ, Fin.val_zero, Nat.not_lt_zero, Nat.succ_ne_zero, ↓reduceDIte]
          rfl
      have hs (i : Fin k) : faceMul i.succ (ins a (ins b x)) =
          ins a (faceMul i (ins b x)) := by
        funext j
        cases j using Fin.cases
        · simp [faceMul, ins]
        · rename_i j
          change faceMul i.succ (ins a (ins b x)) j.succ = faceMul i (ins b x) j
          simp only [faceMul, Fin.val_succ, Nat.succ_lt_succ_iff, Nat.succ.injEq]
          split_ifs <;> rfl
      have ht : (fun i : Fin (k+1) => ins a (ins b x) i.castSucc) =
          ins a (fun i : Fin k => ins b x i.castSucc) := by
        funext i
        cases i using Fin.cases <;> rfl
      have hn (i : ℕ) : (-1 : ℤ) ^ (i + 1 + 1) = -((-1 : ℤ) ^ (i+1)) := by
        rw [pow_succ, mul_neg_one]
      unfold T hochschildDiff
      rw [Fin.sum_univ_succ]
      simp only [h0, hs, ht,
        Fin.val_zero, Fin.val_succ, hn, neg_smul, Finset.sum_neg_distrib]
      rw [show Fin.last (k+1) = (Fin.last k).succ from rfl]
      simp only [ins, Fin.cons_succ, Fin.cons_zero]
      abel
    have base (g : C 0) (a : A) (x : Fin 0 → A) :
        T 0 g (ins a x) = -(g x * a) := by
      have he (v : Fin 0 → A) : v = x := Subsingleton.elim _ _
      rw [show T 0 g (ins a x) = hochschildDiff 0 g (ins a x) - a * g x by rfl, low, he Fin.elim0]
      change a * g x - g x * a - a * g x = _
      abel
    let shift {k : ℕ} (a : A) (g : C (k+1)) : C (k+1) :=
      fun x => g (ins (a * x 0) (fun i => x i.succ))
    have sh {k : ℕ} (a b : A) (g : C (k+1)) (x : Fin k → A) :
        shift a g (ins b x) = g (ins (a*b) x) := by simp [shift, ins]
    have compat (k : ℕ) (g : C (k+1)) (a b : A) (x : Fin (k+1) → A) :
        T (k+1) (shift a g) (ins b x) = T (k+1) g (ins (a*b) x) := by
      rw [decomp x, recT, recT, sh, mul_assoc]
      simp only [sh]
    have neg (k : ℕ) (g : C k) (x : Fin (k+1) → A) :
        T k (fun y => -g y) x = -T k g x := by
      simpa using mul k (-1) g x
    have sq (k : ℕ) (g : C k) (x : Fin (k+2) → A) :
        T (k+1) (T k g) x = 0 := by
      induction k with
      | zero =>
        rw [decomp x]
        generalize x 0 = a
        generalize (fun i : Fin 1 => x i.succ) = y
        rw [decomp y, recT, base, base, base, neg_mul, mul_assoc]
        abel
      | succ k ih =>
        rw [decomp x]
        generalize x 0 = a
        generalize (fun i : Fin (k+2) => x i.succ) = y
        have eq : (fun v => T (k+1) g (ins a v)) =
            (fun v => -shift a g v - T k (fun w => g (ins a w)) v) := by
          funext v
          rw [decomp v, recT, sh]
        rw [decomp y, recT, eq, add, neg, compat, ih]
        abel
    have diff (k : ℕ) (g : C k) (a : A) (x : Fin k → A) :
        hochschildDiff k g (ins a x) = a * g x + T k g (ins a x) := by
      simp only [T, ins, Fin.cons_zero, Fin.cons_succ]
      abel
    funext x
    rw [decomp x]
    generalize x 0 = a
    generalize (fun i : Fin (n+1) => x i.succ) = y
    have eq : (fun v => hochschildDiff n f (ins a v)) =
        (fun v => a * f v - -T n f (ins a v)) := by
      funext v
      rw [diff, sub_neg_eq_add]
    have hz := sq n f (ins a y)
    rw [decomp y, recT] at hz
    rw [decomp y, diff, recT, eq, add, mul, neg, diff, diff]
    simp only [Pi.zero_apply, mul_add, mul_assoc]
    abel_nf at hz ⊢
    exact hz
  · intro A _ f
    constructor
    · intro h a
      have he := congrFun h (fun _ => a)
      rw [low] at he
      exact sub_eq_zero.mp he
    · intro h
      funext x
      exact (low A f x).trans (sub_eq_zero.mpr (h _))
  · intro A _ f
    have one (x : Fin 1 → A) : x = fun _ => x 0 := by
      funext i
      rw [Subsingleton.elim i (0 : Fin 1)]
    have ev (x : Fin 2 → A) : hochschildDiff 1 f x =
        x 0 * f (fun _ => x 1) - f (fun _ => x 0 * x 1) + f (fun _ => x 0) * x 1 := by
      simp only [hochschildDiff, Fin.sum_univ_one]
      rw [one (faceMul 0 x), one (fun j : Fin 1 => x j.succ),
        one (fun j : Fin 1 => x j.castSucc)]
      norm_num [faceMul, Fin.last, sub_eq_add_neg]
    constructor
    · constructor
      · intro h a b
        have he := congrFun h ![a,b]
        rw [ev] at he
        change a * f (fun _ => b) - f (fun _ => a * b) + f (fun _ => a) * b = 0 at he
        exact sub_eq_zero.mp (by
          calc
            _ = -(a * f (fun _ => b) - f (fun _ => a * b) + f (fun _ => a) * b) := by abel
            _ = 0 := by rw [he, neg_zero])
      · intro h
        funext x
        rw [ev, h]
        change _ = (0 : A)
        abel
    · constructor
      · rintro ⟨g, rfl⟩
        exact ⟨g Fin.elim0, fun a => low A g (fun _ => a)⟩
      · rintro ⟨z, hz⟩
        refine ⟨fun _ => z, ?_⟩
        funext x
        rw [one x, low, hz]
  · intro A _ η
    let z := η.app A 1
    have hz (M : Type) [AddCommGroup M] [Module A M] (m : M) : η.app M m = z • m := by
      obtain ⟨g, hg⟩ := act A M m
      simpa [hg, z] using η.natural A M g 1
    refine ⟨z, ⟨?_, hz⟩, ?_⟩
    · intro a
      have h := (η.app A).map_smul a (1 : A)
      rw [hz, hz] at h
      simpa using h.symm
    · intro a ha
      simpa [z] using (ha.2 A 1).symm
  · intro k _ θ
    obtain ⟨z, ⟨hc, hz⟩, hu⟩ := chain _ θ
    clear act chain low
    have he : z = z 0 0 • (1 : Matrix (Fin 2) (Fin 2) k) := by
      have e := hc !![0,1;0,0]
      have g := hc !![0,0;1,0]
      have a := congrFun (congrFun e 0) 0
      have b := congrFun (congrFun e 0) 1
      have c := congrFun (congrFun g 0) 0
      simp [Matrix.mul_apply, Fin.sum_univ_two] at a b c
      ext i j
      fin_cases i <;> fin_cases j
      · simp
      · simpa [Matrix.one_apply] using c.symm
      · simpa [Matrix.one_apply] using a
      · simpa using b
    refine ⟨z 0 0, fun X n x => by rw [hz, ← he], ?_⟩
    intro c h
    have eq := hu (c • 1) ⟨fun a => by simp, h⟩
    simpa using congrFun (congrFun eq 0) 0
