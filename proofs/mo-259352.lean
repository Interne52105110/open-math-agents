import OMAStatements.S_mo_259352
import Mathlib

/-!
Transpose switches the two fan descriptions. Compose the dual maps
using matrix multiplication. Four test vectors distinguish the four
quadrants, so three cones cannot cover their four distinct duals.
-/

open OMA.S_mo_259352 in
theorem OMA.solution : type_of% @OMA.S_mo_259352.main := by
  classical
  have sf (n) (f : Fin n → ℤ) : sumFin n f = ∑ i, f i := by
    induction n with
    | zero => simp [sumFin]
    | succ n ih => rw [sumFin, ih, Fin.sum_univ_castSucc]; rfl
  have sat (n) (σ : RationalCone n) : IsSaturated n (InDualMonoid n σ) := by
    intro d m hd h v hv
    specialize h v hv
    simp only [pairing, sf, mul_assoc, ← Finset.mul_sum] at h
    rw [pairing, sf]
    exact nonneg_of_mul_nonneg_right h (by exact_mod_cast hd : (0 : ℤ) < d)
  let M {n} (A : IntMat n) : Matrix (Fin n) (Fin n) ℤ := Matrix.of A
  have mm {n} (A B : IntMat n) : matMul A B = M A * M B := by
    funext i j
    exact sf n (fun k => A i k * B k j)
  have mi (n) : idMat n = (1 : Matrix (Fin n) (Fin n) ℤ) := by
    funext i j
    exact Matrix.one_apply.symm
  have mi' {n} (A : GLnZ n) : M A.mat * M A.inv = 1 :=
    (mm _ _).symm.trans (A.mul_inv.trans (mi n))
  have im' {n} (A : GLnZ n) : M A.inv * M A.mat = 1 :=
    (mm _ _).symm.trans (A.inv_mul.trans (mi n))
  let tr {n} (A : GLnZ n) : GLnZ n :=
    ⟨fun i j => A.mat j i, fun i j => A.inv j i,
      by
        refine (mm _ _).trans (Eq.trans ?_ (mi n).symm)
        change (M A.mat).transpose * (M A.inv).transpose = 1
        rw [← Matrix.transpose_mul, im', Matrix.transpose_one],
      by
        refine (mm _ _).trans (Eq.trans ?_ (mi n).symm)
        change (M A.inv).transpose * (M A.mat).transpose = 1
        rw [← Matrix.transpose_mul, mi', Matrix.transpose_one]⟩
  have dual {n} (A : GLnZ n) (σ : RationalCone n) (m) :
      InDualMonoid n (mapCone A σ) m ↔ InDualMonoid n σ (matVec (tr A).mat m) := by
    have e (v) : pairing n m (matVec A.mat v) = pairing n (matVec (tr A).mat m) v := by
      simp only [pairing, matVec, sf, Finset.mul_sum, Finset.sum_mul, tr]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp [InDualMonoid, mapCone, e]
  have iffGL (n) (F H : Fan n) : ToricIsoData n F H ↔ FanEquivGL n F H := by
    constructor
    · rintro ⟨A, h, k⟩
      refine ⟨tr A, ?_, ?_⟩
      · intro σ hs
        obtain ⟨τ, ht, e⟩ := h σ hs
        exact ⟨τ, ht, fun m => (dual (tr A) σ m).trans (e m).symm⟩
      · intro τ ht
        obtain ⟨σ, hs, e⟩ := k τ ht
        exact ⟨σ, hs, fun m => (dual (tr A) σ m).trans (e m).symm⟩
    · rintro ⟨A, h, k⟩
      refine ⟨tr A, ?_, ?_⟩
      · intro σ hs
        obtain ⟨τ, ht, e⟩ := h σ hs
        exact ⟨τ, ht, fun m => (e m).symm.trans (dual A σ m)⟩
      · intro τ ht
        obtain ⟨σ, hs, e⟩ := k τ ht
        exact ⟨σ, hs, fun m => (e m).symm.trans (dual A σ m)⟩
  have mv {n} (A : IntMat n) (x : LatticeVec n) :
      matVec A x = (M A).mulVec x := by
    funext i
    exact sf n (fun j => A i j * x j)
  have shear : FanEquivGL 2 fanP2 fanP2Sheared := by
    let B : IntMat 2 := ![![1,-1], ![0,1]]
    let A : GLnZ 2 := ⟨shearMat2, B,
      by funext i j; fin_cases i <;> fin_cases j <;> decide +kernel,
      by funext i j; fin_cases i <;> fin_cases j <;> decide +kernel⟩
    change FanEquivGL 2 fanP2 (fanP2.map (mapCone A))
    refine ⟨A, fun σ hs => ⟨_, List.mem_map_of_mem hs, fun _ => Iff.rfl⟩, ?_⟩
    intro τ ht
    obtain ⟨σ, hs, rfl⟩ := List.mem_map.mp ht
    exact ⟨σ, hs, fun _ => Iff.rfl⟩
  have diff : ¬ FanEquivGL 2 fanP2 fanP1xP1 := by
    rintro ⟨A, _, k⟩
    let code (σ : RationalCone 2) : Bool × Bool × Bool × Bool :=
      (decide (InDualMonoid 2 σ (vec2 1 1)), decide (InDualMonoid 2 σ (vec2 (-1) 1)),
       decide (InDualMonoid 2 σ (vec2 (-1) (-1))), decide (InDualMonoid 2 σ (vec2 1 (-1))))
    have sub : (fanP1xP1.map code).toFinset ⊆ (fanP2.map (code ∘ mapCone A)).toFinset := by
      intro b hb
      obtain ⟨τ, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
      obtain ⟨σ, hs, e⟩ := k τ ht
      apply List.mem_toFinset.mpr
      exact List.mem_map.mpr ⟨σ, hs, by
        have eq : InDualMonoid 2 (mapCone A σ) = InDualMonoid 2 τ := funext fun m => propext (e m)
        simp only [Function.comp_apply, code, eq]⟩
    have le := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
    have four : (fanP1xP1.map code).toFinset.card = 4 := by
      simp [fanP1xP1, code, InDualMonoid, pairing, sumFin, vec2]
    rw [four, List.length_map] at le
    exact (by decide : ¬ 4 ≤ fanP2.length) le
  refine ⟨?_, ?_, iffGL, ?_, ⟨shear, (iffGL _ _ _).mpr shear⟩,
    ⟨diff, fun h => diff ((iffGL _ _ _).mp h)⟩⟩
  · intro n σ
    refine ⟨⟨?_, ?_⟩, sat n σ⟩
    · intro v _
      simp [pairing, sf]
    · intro x y hx hy v hv
      simpa only [pairing, sf, add_mul, Finset.sum_add_distrib] using
        add_nonneg (hx v hv) (hy v hv)
  · have ns : ¬ IsSaturated 1 cuspidalMonoid := fun h =>
      (by unfold cuspidalMonoid; norm_num : ¬ cuspidalMonoid (fun _ => 1)) (h 2 (fun _ => 1) (by decide)
        (Or.inr (by decide)))
    refine ⟨⟨Or.inl rfl, ?_⟩, ⟨fun _ => 3, fun _ => 2, Or.inr (by decide),
      Or.inr (by decide), rfl⟩, ns, ?_⟩
    · intro x y hx hy
      change x 0 = 0 ∨ 2 ≤ x 0 at hx
      change y 0 = 0 ∨ 2 ≤ y 0 at hy
      change x 0 + y 0 = 0 ∨ 2 ≤ x 0 + y 0
      omega
    · intro σ h
      apply ns
      rw [show cuspidalMonoid = InDualMonoid 1 σ from funext fun m => propext (h m)]
      exact sat _ _
  · intro n
    simp only [← iffGL]
    refine ⟨?_, ?_, ?_⟩
    · intro F
      let A : GLnZ n := ⟨idMat n, idMat n,
        by
          refine (mm _ _).trans (Eq.trans ?_ (mi n).symm)
          have h : M (idMat n) = 1 := mi n
          rw [h, one_mul],
        by
          refine (mm _ _).trans (Eq.trans ?_ (mi n).symm)
          have h : M (idMat n) = 1 := mi n
          rw [h, one_mul]⟩
      have e (σ : RationalCone n) (m) : InDualMonoid n σ m ↔
          InDualMonoid n σ (matVec A.mat m) := by
        rw [mv]
        change _ ↔ InDualMonoid n σ ((1 : Matrix (Fin n) (Fin n) ℤ).mulVec m)
        rw [Matrix.one_mulVec]
      exact ⟨A, fun σ hs => ⟨σ, hs, e σ⟩, fun σ hs => ⟨σ, hs, e σ⟩⟩
    · rintro F H ⟨A, h, k⟩
      let B : GLnZ n := ⟨A.inv, A.mat, A.inv_mul, A.mul_inv⟩
      have rev (σ τ : RationalCone n) (e : ∀ m, InDualMonoid n τ m ↔
          InDualMonoid n σ (matVec A.mat m)) (m) :
          InDualMonoid n σ m ↔ InDualMonoid n τ (matVec B.mat m) := by
        rw [e, mv, mv, Matrix.mulVec_mulVec]
        change _ ↔ InDualMonoid n σ ((M A.mat * M A.inv).mulVec m)
        rw [mi', Matrix.one_mulVec]
      refine ⟨B, ?_, ?_⟩
      · intro τ ht
        obtain ⟨σ, hs, e⟩ := k τ ht
        exact ⟨σ, hs, rev σ τ e⟩
      · intro σ hs
        obtain ⟨τ, ht, e⟩ := h σ hs
        exact ⟨τ, ht, rev σ τ e⟩
    · rintro F H K ⟨A, h, k⟩ ⟨B, u, v⟩
      let C : GLnZ n := ⟨matMul A.mat B.mat, matMul B.inv A.inv,
        by
          refine (mm _ _).trans (Eq.trans ?_ (mi n).symm)
          have prodM (X Y : IntMat n) : M (matMul X Y) = M X * M Y := mm X Y
          rw [prodM, prodM]
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc (M B.mat), mi', one_mul, mi'],
        by
          refine (mm _ _).trans (Eq.trans ?_ (mi n).symm)
          have prodM (X Y : IntMat n) : M (matMul X Y) = M X * M Y := mm X Y
          rw [prodM, prodM]
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc (M A.inv), im', one_mul, im']⟩
      have comp (m) : matVec C.mat m = matVec A.mat (matVec B.mat m) := by
        rw [mv, mv, mv, Matrix.mulVec_mulVec]
        have e : M C.mat = M A.mat * M B.mat := mm A.mat B.mat
        rw [e]
      refine ⟨C, ?_, ?_⟩
      · intro σ hs
        obtain ⟨τ, ht, e⟩ := h σ hs
        obtain ⟨ρ, hr, d⟩ := u τ ht
        exact ⟨ρ, hr, fun m => by rw [comp, d, e]⟩
      · intro ρ hr
        obtain ⟨τ, ht, d⟩ := v ρ hr
        obtain ⟨σ, hs, e⟩ := k τ ht
        exact ⟨σ, hs, fun m => by rw [comp, d, e]⟩
