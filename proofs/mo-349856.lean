import OMAStatements.S_mo_349856
import Mathlib

/-!
Recover the profile from the row sums and use the shift of the
weighted sum to measure excess degree. Realize prescribed order and
degree by placing one cycle at the required length and the rest at
length one. The dimension formulas follow by induction.
-/

open OMA.S_mo_349856 in
theorem OMA.solution : type_of% @OMA.S_mo_349856.main := by
  have shift (l : List ℕ) (s : ℕ) :
      weightedSum (s+1) l = weightedSum s l + listSum l := by
    induction l generalizing s with
    | nil => rfl
    | cons a l ih =>
      rw [weightedSum, weightedSum, ih (s+1), listSum]
      ring
  have age (n : ℕ) (l : List ℕ) (s : ℕ) :
      ageDoubleAux n s l = n * weightedSum s l := by
    induction l generalizing s with
    | nil => simp [ageDoubleAux, weightedSum]
    | cons a l ih => rw [ageDoubleAux, weightedSum, mul_add, ih]
  have rep (m s : ℕ) :
      weightedSum s (List.replicate m 0 ++ [1]) = s+m ∧
      listSum (List.replicate m 0 ++ [1]) = 1 ∧
      centralizerProd s (List.replicate m 0 ++ [1]) = s+m := by
    induction m generalizing s with
    | zero => simp [weightedSum, listSum, centralizerProd, natFact]
    | succ m ih =>
      obtain ⟨a,b,c⟩ := ih (s+1)
      simp [List.replicate_succ, weightedSum, listSum, centralizerProd, natFact, a, b, c]
      omega
  have zero (l : List ℕ) (s : ℕ) (hs : 0 < s)
      (ht : ∀ a, l.getLast? = some a → a ≠ 0) : weightedSum s l = 0 ↔ l = [] := by
    induction l generalizing s with
    | nil => simp [weightedSum]
    | cons a l ih =>
      cases l with
      | nil =>
        have := ht a rfl
        simp [weightedSum, hs.ne', this]
      | cons b l =>
        have h := ih (s+1) (by omega) ht
        rw [weightedSum]
        simp [h]
  have make (b k d : ℕ) (hb : 1 ≤ b) (hk : 1 ≤ k) (hd : k ≤ d) :
      ∃ x : FockMonomial b, x.order = k ∧ x.tDegree = d := by
    have row : ∀ n : ℕ, ∃ f : Fin b → ℕ, finSum b f = n := by
      cases b with
      | zero => omega
      | succ b =>
        intro n
        refine ⟨fun i => if i.val = b then n else 0, ?_⟩
        have z (m : ℕ) (f : Fin m → ℕ) (h : ∀ i, f i = 0) : finSum m f = 0 := by
          induction m with
          | zero => rfl
          | succ m ih => rw [finSum, ih _ (fun i => h _), h, add_zero]
        rw [finSum, z _ _ (by intro i; exact if_neg (Nat.ne_of_lt i.isLt))]
        simp
    choose f hf using row
    by_cases e : k = d
    · refine ⟨⟨[f k], ?_⟩, ?_, ?_⟩
      · simp [hf, show k ≠ 0 by omega]
      · simp [FockMonomial.order, listSum, hf]
      · simp [FockMonomial.tDegree, weightedSum, hf, e]
    · let m := d-k-1
      refine ⟨⟨f (k-1) :: (List.replicate m (f 0) ++ [f 1]), ?_⟩, ?_, ?_⟩
      · intro a ha
        rw [← List.cons_append, List.getLast?_concat] at ha
        cases ha
        simp [hf]
      · simp [FockMonomial.order, List.map_replicate, hf, listSum, (rep m 2).2.1]
        omega
      · simp [FockMonomial.tDegree, List.map_replicate, hf, weightedSum, (rep m 2).1]
        unfold m
        omega
  refine ⟨⟨fun _ _ => ⟨rfl,rfl,rfl⟩, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_⟩, ⟨?_, make⟩⟩
  · intro b y
    have e : y.cohom.map (finSum b) = y.sector.mults := by
      apply List.ext_getElem
      · rw [List.length_map, y.hlen]
      · intro i hi _
        rw [List.getElem_map, y.hdeg]
    rcases y with ⟨⟨m,hm⟩,l,hl,hd⟩
    change l.map (finSum b) = m at e
    subst m
    exact ⟨rfl,rfl,rfl⟩
  · intro b
    have h (n : ℕ) : symDim n 0 = 1 ∧ symDim n 1 = n ∧
        2*symDim n 2 = n*(n+1) ∧ 6*symDim n 3 = n*(n+1)*(n+2) := by
      induction n with
      | zero => simp [symDim]
      | succ n ih =>
        obtain ⟨_,h1,h2,h3⟩ := ih
        simp only [symDim, h1]
        refine ⟨trivial, trivial, ?_, ?_⟩ <;> nlinarith
    obtain ⟨a,c,e,g⟩ := h b
    simp [sectorDim,a,c]
    constructor <;> nlinarith
  · intro lam
    have fac (n) : 0 < natFact n := by
      induction n with
      | zero => decide
      | succ n ih => rw [natFact]; exact Nat.mul_pos (by omega) ih
    have pos (l : List ℕ) (s : ℕ) (hs : 0 < s) : 0 < centralizerProd s l := by
      induction l generalizing s with
      | nil => exact Nat.one_pos
      | cons a l ih =>
        rw [centralizerProd]
        exact Nat.mul_pos (Nat.mul_pos (pow_pos hs _) (fac a)) (ih _ (by omega))
    exact pos _ 1 Nat.one_pos
  · intro r hr
    obtain ⟨a,b,c⟩ := rep (r-1) 1
    rw [show 1+(r-1) = r by omega] at a c
    exact ⟨a,b,c,fun n => (age n (List.replicate (r-1) 0 ++ [1]) 0).trans (by rw [(rep (r-1) 0).1, zero_add])⟩
  · intro m hm
    simp [CycleProfile.symDeg, CycleProfile.numCycles, CycleProfile.centralizerOrder,
      untwistedProfile, weightedSum, listSum, centralizerProd]
  · intro n lam
    unfold CycleProfile.ageDouble CycleProfile.symDeg CycleProfile.numCycles
    rw [age, shift lam.mults 0, Nat.add_sub_cancel]
  · intro n hn lam
    unfold CycleProfile.ageDouble CycleProfile.symDeg CycleProfile.numCycles
    rw [age, shift lam.mults 0]
    simp [show n ≠ 0 by omega]
  · intro b d hb
    have ex : ∃ x : FockMonomial b, x.tDegree = d := by
      by_cases h : d = 0
      · exact ⟨fockEmpty b,h.symm⟩
      obtain ⟨x,_,e⟩ := make b 1 d hb le_rfl (by omega)
      exact ⟨x,e⟩
    obtain ⟨x,hx⟩ := ex
    exact ⟨fun m => ⟨fun _ => m,x⟩, fun _ => hx, fun _ _ h =>
      congrArg (fun z : FockWithZero b => z.zeroExp ⟨0,hb⟩) h⟩
  · intro b x h
    have he := (zero _ 1 Nat.one_pos (fockToOrb x).sector.noTrail).mp h
    change x.rows.map (finSum b) = [] at he
    cases x
    simp at he
    subst_vars
    rfl
  · intro b x
    let l := (fockToOrb x).sector
    change l.numCycles ≤ l.symDeg ∧ (l.numCycles = l.symDeg ↔ x.rows.length ≤ 1)
    have len : l.mults.length = x.rows.length := List.length_map (finSum b)
    rw [← len]
    unfold CycleProfile.symDeg CycleProfile.numCycles
    rw [shift l.mults 0]
    refine ⟨by omega, ?_⟩
    have ht := l.noTrail
    cases he : l.mults with
    | nil => simp [weightedSum]
    | cons a t =>
      rw [he] at ht
      cases t with
      | nil => simp [weightedSum]
      | cons b t =>
        have h := zero (b::t) 1 Nat.one_pos ht
        rw [weightedSum]
        simp [h]
