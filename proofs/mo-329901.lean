import OMAStatements.S_mo_329901
import Mathlib

/-!
The second part is the kernel description of Γ(M). For the first part let B k be the set of
reductions mod M of the words in `candidates k`. B (k+1) = B k ∪ S B k ∪ T B k, so the chain
B k increases, and once it stalls it is constant. All B k lie in a set with at most M^4
elements, so the chain stalls before step M^4. Every reduction of an element of SL(2,ℤ) lies
in some B k (S and T generate; inverses are positive powers in the finite group SL(2, ZMod M)).
A word with the same reduction mod M as g ∈ Γ(N) lies in Γ(N) since N ∣ M.
-/

open scoped MatrixGroups in
open Matrix CongruenceSubgroup ModularGroup in
theorem OMA.solution : type_of% @OMA.S_mo_329901.main := by
  classical
  intro N M hM hNM
  have hNZ : NeZero M := ⟨by omega⟩
  have hred : ∀ g w : SL(2, ℤ), OMA.S_mo_329901.reduce M g = OMA.S_mo_329901.reduce M w ↔
      g⁻¹ * w ∈ Gamma M := by
    intro g w
    unfold OMA.S_mo_329901.reduce
    rw [Gamma_mem', map_mul, map_inv, inv_mul_eq_one]
  refine ⟨?_, hred⟩
  intro g hg
  obtain ⟨B, hB⟩ : ∃ B : ℕ → Finset SL(2, ZMod M), ∀ k,
      B k = ((OMA.S_mo_329901.candidates k).map (OMA.S_mo_329901.reduce M)).toFinset :=
    ⟨_, fun _ => rfl⟩
  have memB : ∀ k x, x ∈ B k ↔
      ∃ c ∈ OMA.S_mo_329901.candidates k, OMA.S_mo_329901.reduce M c = x := by
    intro k x
    rw [hB, List.mem_toFinset, List.mem_map]
  have candSucc : ∀ k c, c ∈ OMA.S_mo_329901.candidates (k + 1) ↔
      c ∈ OMA.S_mo_329901.candidates k ∨ (∃ d ∈ OMA.S_mo_329901.candidates k, S * d = c) ∨
        ∃ d ∈ OMA.S_mo_329901.candidates k, T * d = c := by
    intro k c
    simp only [OMA.S_mo_329901.candidates, List.mem_append, List.mem_map, or_assoc]
  have stepX : ∀ x ∈ ({S, T} : Set SL(2, ℤ)), ∀ k z, z ∈ B k →
      OMA.S_mo_329901.reduce M x * z ∈ B (k + 1) := by
    intro x hx k z hz
    obtain ⟨c, hc, rfl⟩ := (memB k z).1 hz
    refine (memB _ _).2 ⟨x * c, ?_, map_mul _ _ _⟩
    rcases hx with rfl | rfl
    · exact (candSucc k _).2 (Or.inr (Or.inl ⟨c, hc, rfl⟩))
    · exact (candSucc k _).2 (Or.inr (Or.inr ⟨c, hc, rfl⟩))
  have mono : ∀ k z, z ∈ B k → z ∈ B (k + 1) := by
    intro k z hz
    obtain ⟨c, hc, rfl⟩ := (memB k z).1 hz
    exact (memB _ _).2 ⟨c, (candSucc k _).2 (Or.inl hc), rfl⟩
  have stab : ∀ k, B k = B (k + 1) → B (k + 1) = B (k + 2) := by
    intro k hk
    ext z
    refine ⟨mono _ z, fun hz => ?_⟩
    obtain ⟨c, hc, rfl⟩ := (memB _ z).1 hz
    rcases (candSucc _ c).1 hc with h | ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
    · exact (memB _ _).2 ⟨c, h, rfl⟩
    · have h1 : OMA.S_mo_329901.reduce M d ∈ B k := hk ▸ (memB _ _).2 ⟨d, hd, rfl⟩
      rw [map_mul]
      exact stepX S (by simp) k _ h1
    · have h1 : OMA.S_mo_329901.reduce M d ∈ B k := hk ▸ (memB _ _).2 ⟨d, hd, rfl⟩
      rw [map_mul]
      exact stepX T (by simp) k _ h1
  have monoLe : ∀ k i, B k ⊆ B (k + i) := by
    intro k i
    induction i with
    | zero => exact Finset.Subset.refl _
    | succ i ih => exact fun z hz => mono _ z (ih hz)
  have one0 : (1 : SL(2, ZMod M)) ∈ B 0 :=
    (memB 0 _).2 ⟨1, by simp [OMA.S_mo_329901.candidates], map_one _⟩
  have grow : ∀ k, (∀ j < k, B j ≠ B (j + 1)) → k + 1 ≤ (B k).card := by
    intro k
    induction k with
    | zero =>
      intro _
      have := Finset.card_pos.2 ⟨_, one0⟩
      omega
    | succ k ih =>
      intro h
      have h1 := ih (fun j hj => h j (by omega))
      have h2 : B k ⊂ B (k + 1) :=
        Finset.ssubset_iff_subset_ne.2 ⟨fun z hz => mono k z hz, h k (by omega)⟩
      have := Finset.card_lt_card h2
      omega
  have cardB : ∀ k, (B k).card ≤ M ^ 4 := by
    intro k
    calc (B k).card ≤ (Finset.univ : Finset (Fin 2 → Fin 2 → ZMod M)).card :=
          Finset.card_le_card_of_injOn
            (fun A => ((A : Matrix (Fin 2) (Fin 2) (ZMod M)) : Fin 2 → Fin 2 → ZMod M))
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ hab => Subtype.ext hab)
      _ = M ^ 4 := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin]
        ring
  obtain ⟨j, hj, hjeq⟩ : ∃ j < M ^ 4, B j = B (j + 1) := by
    by_contra hcon
    have h' : ∀ j < M ^ 4, B j ≠ B (j + 1) := fun j hj he => hcon ⟨j, hj, he⟩
    have := grow (M ^ 4) h'
    have := cardB (M ^ 4)
    omega
  have D : ∀ i, B (j + i) = B (j + i + 1) := by
    intro i
    induction i with
    | zero => exact hjeq
    | succ i ih => exact stab _ ih
  have C : ∀ i, B (j + i) = B j := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => exact (D i).symm.trans ih
  have hall : ∀ k, B k ⊆ B (M ^ 4) := by
    intro k
    rcases le_total k (M ^ 4) with h | h
    · have := monoLe k (M ^ 4 - k)
      rwa [Nat.add_sub_cancel' h] at this
    · have e1 := C (k - j)
      rw [Nat.add_sub_cancel' (by omega : j ≤ k)] at e1
      have e2 := C (M ^ 4 - j)
      rw [Nat.add_sub_cancel' (by omega : j ≤ M ^ 4)] at e2
      exact fun z hz => (e1.trans e2.symm) ▸ hz
  have powS : ∀ x : SL(2, ZMod M), (∀ k z, z ∈ B k → x * z ∈ B (k + 1)) →
      ∀ n k z, z ∈ B k → x ^ n * z ∈ B (k + n) := by
    intro x hx n
    induction n with
    | zero => intro k z hz; simpa using hz
    | succ n ih =>
      intro k z hz
      rw [pow_succ', mul_assoc, ← add_assoc]
      exact hx _ _ (ih k z hz)
  have hU : ∀ y : SL(2, ℤ), ∃ k, OMA.S_mo_329901.reduce M y ∈ B k := by
    intro y
    have hy : y ∈ Subgroup.closure ({S, T} : Set SL(2, ℤ)) := by
      rw [SpecialLinearGroup.SL2Z_generators]
      exact Subgroup.mem_top y
    induction hy using Subgroup.closure_induction_left with
    | one => exact ⟨0, by rw [map_one]; exact one0⟩
    | mul_left x hx y _ ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, by rw [map_mul]; exact stepX x hx k _ hk⟩
    | inv_mul_cancel x hx y _ ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨r, hr⟩ : ∃ r, OMA.S_mo_329901.reduce M x = r := ⟨_, rfl⟩
      have hpow : r ^ (orderOf r - 1) * r = 1 := by
        rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos r), pow_orderOf_eq_one]
      refine ⟨k + (orderOf r - 1), ?_⟩
      rw [map_mul, map_inv, hr, ← eq_inv_of_mul_eq_one_left hpow]
      exact powS r (fun k z hz => hr ▸ stepX x hx k z hz) _ k _ hk
  obtain ⟨k, hk⟩ := hU g
  obtain ⟨w, hw, hwr⟩ := (memB _ _).1 (hall k hk)
  refine ⟨w, hw, ?_, (hred g w).1 hwr.symm⟩
  have he : ∀ i j, ((w i j : ℤ) : ZMod M) = ((g i j : ℤ) : ZMod M) := by
    intro i j
    have := congrArg (fun A : SL(2, ZMod M) => (A : Matrix (Fin 2) (Fin 2) (ZMod M)) i j) hwr
    exact this
  have hN : ∀ i j, ((w i j : ℤ) : ZMod N) = ((g i j : ℤ) : ZMod N) := by
    intro i j
    have := congrArg (ZMod.castHom hNM (ZMod N)) (he i j)
    simpa using this
  rw [Gamma_mem] at hg ⊢
  simp only [hN]
  exact hg
