import OMAStatements.S_mo_131272
import Mathlib

/-!
Squaring an upper triangular conjugate would exhibit a square root of d.
Check the block permutations explicitly and reduce diagonal commutation to scalar equations.
-/

open OMA.S_mo_131272 in
theorem OMA.solution : type_of% @OMA.S_mo_131272.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n f g h w v
    refine ⟨rfl, rfl, rfl, fun hw hv => ⟨?_, hw⟩⟩
    funext i
    change w (f (g (v i))) = w (f (v (w (g (v i)))))
    exact congrArg (fun x => w (f x)) (congrFun hv (g (v i))).symm
  · intro K _ _ _ d hd
    constructor
    · intro a b c e
      constructor <;> funext i j <;> fin_cases i <;> fin_cases j <;>
        simp [mat2Mul, ellipticTorusElem, ellipticS, mat2] <;> ring
    · intro g h gh hg ht
      have asso (A B C : Fin 2 → Fin 2 → K) :
          mat2Mul (mat2Mul A B) C = mat2Mul A (mat2Mul B C) := by
        funext i j
        unfold mat2Mul
        ring
      have one (A : Fin 2 → Fin 2 → K) : mat2Mul mat2One A = A := by
        funext i j
        fin_cases i <;> simp [mat2Mul, mat2One, mat2]
      let M := mat2Mul (mat2Mul g (ellipticS d)) h
      have sq : mat2Mul M M = mat2Mul (mat2Mul g (mat2Mul (ellipticS d) (ellipticS d))) h := by
        unfold M
        rw [asso, ← asso h, ← asso h, hg, one, ← asso (mat2Mul g _), asso g]
      have e := congrFun (congrFun sq 0) 0
      change M 0 0 * M 0 0 + M 0 1 * M 1 0 = _ at e
      change M 1 0 = 0 at ht
      rw [ht, mul_zero, add_zero] at e
      apply hd (M 0 0)
      rw [e]
      have f := congrFun (congrFun gh 0) 0
      simp [mat2Mul, mat2One, ellipticS, mat2] at f ⊢
      linear_combination d * f
  · have a : permConj s4_swapBlocks s4_swapBlocks (permId 4) = permId 4 := by
      funext i
      fin_cases i <;> rfl
    have b : permConj s4_swapBlocks s4_swapBlocks s4_s1 = s4_s3 := by
      funext i
      fin_cases i <;> rfl
    have c : permConj s4_swapBlocks s4_swapBlocks s4_s3 = s4_s1 := by
      funext i
      fin_cases i <;> rfl
    have d : permConj s4_swapBlocks s4_swapBlocks s4_s1s3 = s4_s1s3 := by
      funext i
      fin_cases i <;> rfl
    have ne : s4_s1 ≠ s4_s3 := fun e => absurd (congrFun e 0) (by decide)
    refine ⟨⟨rfl,rfl,fun _ h => h⟩, ⟨a,a,?_⟩, ?_, fun _ h => ⟨h,rfl⟩, ?_,
      fun h => ne (h.2.symm.trans b), fun h => ne (c.symm.trans h.2)⟩
    · rintro _ (rfl|rfl|rfl|rfl)
      · exact Or.inl a
      · exact Or.inr (Or.inr (Or.inl b))
      · exact Or.inr (Or.inl c)
      · exact Or.inr (Or.inr (Or.inr d))
    · rintro (h|h|h|h) <;> exact absurd (congrFun h 0) (by decide)
    · intro x
      constructor
      · rintro ⟨(rfl|rfl|rfl|rfl),h⟩
        · exact Or.inl rfl
        · exact (ne (h.symm.trans b)).elim
        · exact (ne (c.symm.trans h)).elim
        · exact Or.inr rfl
      · rintro (rfl|rfl)
        · exact ⟨Or.inl rfl,a⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)),d⟩
  · have w : permComp s4_w0 s4_w0 = permId 4 := by funext i; fin_cases i <;> rfl
    have s : permConj s4_w0 s4_w0 s4_s1 = s4_s3 := by funext i; fin_cases i <;> rfl
    refine ⟨?_, fun h => absurd (h 0 rfl) (by unfold rootSetJ23; decide), w, s, ?_⟩
    · intro K _ a b c hab _hac hbc ds dt
      have diag (M : Fin 4 → Fin 4 → K) (f : Fin 4 → K) :
          commutes4 M (diag4 f) ↔ ∀ i j, (f i - f j) * M i j = 0 := by
        have l (i j) : mat4Mul M (diag4 f) i j = M i j * f j := by
          fin_cases j <;> simp [mat4Mul, diag4]
        have r (i j) : mat4Mul (diag4 f) M i j = f i * M i j := by
          fin_cases i <;> simp [mat4Mul, diag4]
        unfold commutes4
        simp only [funext_iff, l, r, sub_mul, sub_eq_zero]
        exact forall_congr' fun i => forall_congr' fun j => by rw [mul_comm (M i j), eq_comm]
      rw [diag, diag]
      refine ⟨?_, ?_, ?_⟩
      · intro M hm
        apply (diag M dt).mpr
        intro i j
        have h := (diag M ds).mp hm i j
        have rev (x : K) (hx : (b - a) * x = 0) : x = 0 := hab x (by linear_combination -hx)
        fin_cases i <;> fin_cases j <;> simp [ds, dt] at h ⊢
        · rw [hab _ h, mul_zero]
        · exact h
        · exact h
        · rw [rev _ h, mul_zero]
        · exact h
        · exact h
      · intro i j
        fin_cases i <;> fin_cases j <;> simp [dt, witnessE12]
      · intro h
        exact hbc (sub_eq_zero.mp (by simpa [ds, witnessE12] using h 1 2))
    · rintro _ (rfl|rfl)
      · change inW_s2s3 (permComp s4_w0 s4_w0)
        rw [w]
        exact ⟨rfl, permId 4, rfl, rfl⟩
      · rw [s]
        have e : permComp s4_s3 s4_s3 = permId 4 := by funext i; fin_cases i <;> rfl
        exact ⟨rfl, s4_s3, e, e⟩
