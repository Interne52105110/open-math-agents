import OMAStatements.S_mo_186546
import Mathlib

/-!
Sum both coordinates over the norm shell. Rotation by a unit fixes
this sum after multiplication by the corresponding unit power.
The first two coefficients distinguish the two series, while shifted
series have a triangular coefficient matrix.
-/

open OMA.S_mo_186546 in
theorem OMA.solution : type_of% @OMA.S_mo_186546.main := by
  have sums (n : ℕ) (f : ℕ → ℤ) : natSum n f = ∑ i ∈ Finset.range n, f i := by
    induction n with
    | zero => simp [natSum]
    | succ n ih => rw [natSum,ih,Finset.sum_range_succ]
  let box (n : ℕ) := Finset.Icc (-(n : ℤ)) (n : ℤ)
  have interval (n : ℕ) (f : ℤ → ℤ) : intRangeSum n f = ∑ i ∈ box n, f i := by
    rw [intRangeSum,sums]
    refine Finset.sum_nbij' (fun i => (i : ℤ)-n) (fun i => (i+n).toNat)
      ?_ ?_ ?_ ?_ (fun _ _ => rfl) <;> simp [box] <;> intros <;> omega
  let Q (t : ℤ) (x : ℤ × ℤ) := x.1*x.1 + t*x.1*x.2 + x.2*x.2
  let pts (t : ℤ) (n : ℕ) :=
    ((box n).product (box n)).filter (fun x => Q t x = n)
  have mem (t : ℤ) (ht : t = 0 ∨ t = 1) (n : ℕ) (hn : n ≠ 0) (x : ℤ × ℤ) :
      x ∈ pts t n ↔ Q t x = n := by
    simp only [pts,Finset.mem_filter,and_iff_right_iff_imp]
    intro h
    have bd (a : ℤ) (e : 3*a*a ≤ 4*(n : ℤ)) : -(n : ℤ) ≤ a ∧ a ≤ (n : ℤ) := by
      have : (1 : ℤ) ≤ n := by omega
      constructor <;> by_contra! hh
      · nlinarith [show a ≤ -n-1 by omega]
      · nlinarith [show (n : ℤ)+1 ≤ a by omega]
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (bd _ ?_),
      Finset.mem_Icc.mpr (bd _ ?_)⟩ <;> rcases ht with rfl|rfl <;> unfold Q at h <;>
      nlinarith [sq_nonneg (2*x.1+x.2),sq_nonneg (x.1+2*x.2)]
  have t4 (k n : ℕ) (h : n ≠ 0) :
      theta4 k n = ∑ x ∈ pts 0 n, (gaussPow x.1 x.2 (k-1)).1 := by
    simp [theta4,h,interval,pts,Finset.sum_filter,Finset.sum_product,Q]
  have t3 (k n : ℕ) (h : n ≠ 0) :
      theta3 k n = ∑ x ∈ pts 1 n, (2*(eisPow x.1 x.2 (k-1)).1 + (eisPow x.1 x.2 (k-1)).2) := by
    simp [theta3,h,interval,pts,Finset.sum_filter,Finset.sum_product,Q]
  let M (t : ℤ) (x y : ℤ × ℤ) :=
    (x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1+t*x.2*y.2)
  let u : ℤ × ℤ := (0,1)
  have algebra (t : ℤ) (P : ℤ × ℤ → ℕ → ℤ × ℤ)
      (z : ∀ x, P x 0 = (1,0)) (s : ∀ x m, P x (m+1) = M t (P x m) x) :
      (∀ x y m, P (M t x y) m = M t (P x m) (P y m)) ∧
      (∀ x m n, P x (m+n) = M t (P x m) (P x n)) ∧
      (∀ x d (c : ℤ), P x d = (c,0) → ∀ m, P x (d*m) = (c^m,0)) := by
    have add (x m n) : P x (m+n) = M t (P x m) (P x n) := by
      induction n with
      | zero => simp [z,M]
      | succ n ih =>
        rw [← Nat.add_assoc,s,ih,s]
        ext <;> simp only [M] <;> ring
    refine ⟨?_,add,?_⟩
    · intro x y m
      induction m with
      | zero => simp [z,M]
      | succ m ih =>
        rw [s,ih,s,s]
        ext <;> simp only [M] <;> ring
    · intro x d c h m
      induction m with
      | zero => simp [z]
      | succ m ih => rw [Nat.mul_succ,add,ih,h,pow_succ]; simp [M]
  let G (x : ℤ × ℤ) := gaussPow x.1 x.2
  let E (x : ℤ × ℤ) := eisPow x.1 x.2
  obtain ⟨gMul,gAdd,gPow⟩ := algebra 0 G (fun _ => rfl)
    (by intro x m; simp [G,gaussPow,gaussMul,M])
  obtain ⟨eMul,eAdd,ePow⟩ := algebra 1 E (fun _ => rfl)
    (by intro x m; simp [E,eisPow,eisMul,M])
  have vanish (t : ℤ) (ht : t = 0 ∨ t = 1) (P : ℤ × ℤ → ℕ → ℤ × ℤ)
      (pm : ∀ x y m, P (M t x y) m = M t (P x m) (P y m))
      (pa : ∀ x m n, P x (m+n) = M t (P x m) (P x n))
      (d : ℕ) (hd : 0 < d) (pd : ∀ m, P u (d*m) = (1,0))
      (small : ∀ i : Fin d, i.val ≠ 0 → P u i.val ≠ (1,0))
      (n m : ℕ) (hn : n ≠ 0) (hm : m%d ≠ 0) :
      (∑ x ∈ pts t n, (P x m).1) = 0 ∧ (∑ x ∈ pts t n, (P x m).2) = 0 := by
    have ne : P u m ≠ (1,0) := by
      rw [← Nat.mod_add_div m d,pa,pd]
      simp only [M,mul_one,mul_zero,sub_zero,zero_add,add_zero,Prod.mk.eta]
      exact small ⟨m%d,Nat.mod_lt _ hd⟩ hm
    have rot (f : ℤ × ℤ → ℤ) :
        ∑ x ∈ pts t n, f (M t (P u m) (P x m)) = ∑ x ∈ pts t n, f (P x m) := by
      refine Finset.sum_nbij' (M t u) (fun x => (x.2+t*x.1,-x.1))
        ?_ ?_ ?_ ?_ (fun x _ => by rw [pm])
      · intro x hx
        rw [mem t ht n hn] at hx ⊢
        rw [← hx]
        simp only [Q,M,u]
        ring
      · intro x hx
        rw [mem t ht n hn] at hx ⊢
        rw [← hx]
        simp only [Q]
        ring
      · intro x _
        ext <;> simp [M,u]
      · intro x _
        ext <;> simp [M,u]
    have a := rot Prod.fst
    have b := rot Prod.snd
    simp only [M,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at a b
    have solve (p q a b : ℤ) (hne : (p,q) ≠ (1,0))
        (ha : p*a-q*b = a) (hb : p*b+q*a+t*q*b = b) : a = 0 ∧ b = 0 := by
      let D := (p-1)^2+t*q*(p-1)+q^2
      have nz : D ≠ 0 := by
        intro he
        apply hne
        unfold D at he
        rcases ht with rfl|rfl <;> ext <;>
          nlinarith [sq_nonneg (2*(p-1)+q),sq_nonneg (p-1+2*q)]
      constructor
      · apply (mul_eq_zero.mp (show D*a = 0 by
          unfold D
          linear_combination (p-1+t*q)*ha + q*hb)).resolve_left nz
      · apply (mul_eq_zero.mp (show D*b = 0 by
          unfold D
          linear_combination -q*ha + (p-1)*hb)).resolve_left nz
    exact solve _ _ _ _ ne a b
  have cm (k : ℕ) : HasCMBy chi4 (theta4 k) ∧ HasCMBy chi3 (theta3 k) := by
    refine ⟨⟨rfl,?_⟩,⟨rfl,?_⟩⟩
    · intro n h
      have hn : n%4 = 3 := by unfold chi4 at h; split at h <;> omega
      rw [t4 k n (by omega)]
      apply Finset.sum_eq_zero
      intro x hx
      have he := (mem 0 (Or.inl rfl) n (by omega) x).mp hx
      have e : (x.1*x.1+x.2*x.2)%4 = 3 := by
        simp [Q] at he
        omega
      rw [Int.add_emod,Int.mul_emod,Int.mul_emod x.2 x.2] at e
      have sq (z : ℤ) : (z%4*(z%4))%4 = 0 ∨ (z%4*(z%4))%4 = 1 := by
        have : z%4 = 0 ∨ z%4 = 1 ∨ z%4 = 2 ∨ z%4 = 3 := by omega
        rcases this with f|f|f|f <;> rw [f] <;> decide
      have := sq x.1
      have := sq x.2
      omega
    · intro n h
      have hn : n%3 = 2 := by unfold chi3 at h; split at h <;> omega
      rw [t3 k n (by omega)]
      apply Finset.sum_eq_zero
      intro x hx
      have he := (mem 1 (Or.inr rfl) n (by omega) x).mp hx
      simp [Q] at he
      let y := x.1-x.2
      have e : y*y = (n : ℤ)-3*(x.1*x.2) := by unfold y; linarith
      have f : (y*y)%3 = 2 := by omega
      rw [Int.mul_emod] at f
      have : y%3 = 0 ∨ y%3 = 1 ∨ y%3 = 2 := by omega
      rcases this with g|g|g <;> rw [g] at f <;> contradiction
  have lead (m : ℕ) : theta4 (4*m+1) 1 = 4 ∧ theta3 (6*m+1) 1 = 12 := by
    have g (a b : ℤ) (h : G (a,b) 4 = (1,0)) : gaussPow a b (4*m) = (1,0) := by
      simpa using gPow (a,b) 4 1 h m
    have e (a b : ℤ) (h : E (a,b) 6 = (1,0)) : eisPow a b (6*m) = (1,0) := by
      simpa using ePow (a,b) 6 1 h m
    have tri (f : ℤ → ℤ) : intRangeSum 1 f = 0+f (-1)+f 0+f 1 := rfl
    norm_num [theta4,theta3,tri,g (-1) 0 (by decide),g 0 (-1) (by decide),
      g 0 1 (by decide),g 1 0 (by decide),e (-1) 0 (by decide),e (-1) 1 (by decide),
      e 0 (-1) (by decide),e 0 1 (by decide),e 1 (-1) (by decide),e 1 0 (by decide)]
  refine ⟨?_,?_,?_,?_,cm,?_,?_,lead,?_,?_,?_,?_⟩
  · have per (n : ℕ) : chi4 n = chi4 (n%4) := by unfold chi4; rw [Nat.mod_mod]
    refine ⟨⟨chi4,rfl,?_,?_⟩,rfl⟩
    · intro m n
      have chk : ∀ i j : Fin 4, chi4 (i.val*j.val) = chi4 i.val * chi4 j.val := by decide
      rw [per (m*n),Nat.mul_mod,← per ((m%4)*(n%4)),per m,per n]
      exact chk ⟨_,Nat.mod_lt _ (by decide)⟩ ⟨_,Nat.mod_lt _ (by decide)⟩
    · intro n
      unfold chi4
      split <;> simp
  · have per (n : ℕ) : chi3 n = chi3 (n%3) := by unfold chi3; rw [Nat.mod_mod]
    refine ⟨⟨chi3,rfl,?_,?_⟩,rfl⟩
    · intro m n
      have chk : ∀ i j : Fin 3, chi3 (i.val*j.val) = chi3 i.val * chi3 j.val := by decide
      rw [per (m*n),Nat.mul_mod,← per ((m%3)*(n%3)),per m,per n]
      exact chk ⟨_,Nat.mod_lt _ (by decide)⟩ ⟨_,Nat.mod_lt _ (by decide)⟩
    · intro n
      unfold chi3
      split <;> simp
  · intro χ f
    apply and_congr_right
    intro _
    constructor
    · intro h n ne
      rcases χ.val_range n with e|e|e
      · simp [twistOp,h n e]
      · contradiction
      · simp [twistOp,e]
    · intro h n e
      have he := h n (by omega)
      simp [twistOp,e] at he
      omega
  · rintro χ f g a b ⟨f0,hf⟩ ⟨g0,hg⟩
    exact ⟨by simp [f0,g0],fun n e => by simp [hf n e,hg n e]⟩
  · intro k n h
    by_cases hn : n = 0
    · simp [theta4,hn]
    rw [t4 k n hn]
    exact (vanish 0 (Or.inl rfl) G gMul gAdd 4 (by decide)
      (fun m => by simpa using gPow u 4 1 (by decide) m) (by decide) n _ hn h).1
  · intro k n h
    by_cases hn : n = 0
    · simp [theta3,hn]
    rw [t3 k n hn,Finset.sum_add_distrib,← Finset.mul_sum]
    obtain ⟨a,b⟩ := vanish 1 (Or.inr rfl) E eMul eAdd 6 (by decide)
      (fun m => by simpa using ePow u 6 1 (by decide) m) (by decide) n _ hn h
    unfold E at a b
    rw [a,b,mul_zero,add_zero]
  · intro m a b h
    have e := (cm (12*m+1)).2.2 2 rfl
    have five (f : ℤ → ℤ) :
        intRangeSum 2 f = 0+f (-2)+f (-1)+f 0+f 1+f 2 := rfl
    have g (i j : ℤ) (he : G (i,j) 4 = (-4,0)) :
        gaussPow i j (12*m) = ((-4 : ℤ)^(3*m),0) := by
      rw [show 12*m = 4*(3*m) by ring]
      exact gPow (i,j) 4 (-4) he _
    have c := h 2
    rw [e,mul_zero,add_zero] at c
    have nz : theta4 (12*m+1) 2 ≠ 0 := by
      norm_num [theta4,five,g (-1) (-1) (by decide),g 1 (-1) (by decide),
        g (-1) 1 (by decide),g 1 1 (by decide)]

    have ha := (mul_eq_zero.mp c).resolve_right nz
    have he := h 1
    rw [ha,zero_mul,zero_add,show 12*m = 6*(2*m) by ring,(lead (2*m)).2] at he
    exact ⟨ha,by omega⟩
  · rintro χ d f hd e ⟨f0,hf⟩
    refine ⟨by simp [oldformShift,f0],?_⟩
    intro n h
    unfold oldformShift
    split
    · rename_i hdn
      apply hf
      have t := χ.val_mul d (n/d)
      rw [Nat.mul_div_cancel' hdn,e,one_mul,h] at t
      exact t.symm
    · rfl
  · intro r d f pos lt _ h1 c h i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have e := h (d i)
      unfold linComb at e
      rw [sums,Finset.sum_eq_single_of_mem i.val (Finset.mem_range.mpr i.isLt)] at e
      · simp [i.isLt,oldformShift,Nat.div_self (pos i),h1] at e
        exact e
      · intro j hj ne
        have hj' := Finset.mem_range.mp hj
        rw [dif_pos hj']
        rcases lt_or_gt_of_ne ne with l|l
        · rw [ih ⟨j,hj'⟩ l,zero_mul]
        · have nd : ¬ d ⟨j,hj'⟩ ∣ d i :=
            fun hd => (lt i ⟨j,hj'⟩ l).not_ge (Nat.le_of_dvd (pos i) hd)
          simp [oldformShift,nd]
  · intro t
    have block (d : ℕ) (P : ℕ → Bool) (hp : ∀ m j, P (d*m+j) = P j) :
        countPred (d*t) P = countPred d P * t := by
      induction t with
      | zero => simp [countPred]
      | succ t ih =>
        have add (l : ℕ) : countPred (d*t+l) P = countPred (d*t) P + countPred l P := by
          induction l with
          | zero => simp [countPred]
          | succ l ihl =>
            rw [← Nat.add_assoc,countPred,ihl,add_assoc (d*t),hp]
            rw [add_assoc]
            rfl
        rw [Nat.mul_succ,add,ih,Nat.mul_succ]
    have p4 (m j : ℕ) : supp4 (4*m+j) = supp4 j := by
      unfold supp4 chi4
      rw [show (4*m+j)%4 = j%4 by omega]
    have p3 (m j : ℕ) : supp3 (3*m+j) = supp3 j := by
      unfold supp3 chi3
      rw [show (3*m+j)%3 = j%3 by omega]
    have both (m j : ℕ) : suppBoth (12*m+j) = suppBoth j := by
      unfold suppBoth
      rw [show 12*m = 4*(3*m) by ring,p4,show 4*(3*m) = 3*(4*m) by ring,p3]
    rw [block _ _ p4,block _ _ p3,block _ _ both]
    exact ⟨rfl,rfl,rfl⟩
