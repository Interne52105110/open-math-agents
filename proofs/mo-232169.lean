import OMAStatements.S_mo_232169
import Mathlib

/-!
Split each exponent tuple into two blocks and classify by the first degree.
For large total degree the mixed terms are generated uniformly, by handling
the finitely many small degrees in either block separately. Lift generation
and vanishing together through the filtration.
-/

open OMA.S_mo_232169 in
theorem OMA.solution : type_of% @OMA.S_mo_232169.main := by
  have mixed (O : Type) (u : O) (t : O → O → O) (s : ℕ → O → O) (G : O → Prop)
      (a b c : O) (mul : ∀ x y, G x → G y → G (t x y))
      (swap : ∀ x y z, G (t (t x y) z) ↔ G (t (t x z) y))
      (unit : ∀ x, G (t u x) ↔ G x)
      (splitG : ∀ x n, G (t x (s n c)) ↔ ∀ p ≤ n, G (t (t x (s p a)) (s (n-p) b)))
      (ha : IsHartshorneAmple t s G a) (hb : IsHartshorneAmple t s G b) :
      IsHartshorneAmple t s G c := by
    intro x
    unfold IsHartshorneAmple at ha hb
    choose A hA using ha
    choose B hB using hb
    let L := (Finset.range (A x)).sup (fun p => B (t x (s p a)))
    let R := (Finset.range (B u)).sup (fun q => A (t x (s q b)))
    refine ⟨A x + B u + L + R, fun n hn => (splitG x n).mpr ?_⟩
    intro p hp
    by_cases h : p < A x
    · have hL : B (t x (s p a)) ≤ L := Finset.le_sup
        (f := fun i => B (t x (s i a))) (Finset.mem_range.mpr h)
      exact hB _ _ (by omega)
    by_cases e : n-p < B u
    · have hR : A (t x (s (n-p) b)) ≤ R := Finset.le_sup
        (f := fun i => A (t x (s i b))) (Finset.mem_range.mpr e)
      exact (swap _ _ _).mpr (hA _ _ (by omega))
    exact mul _ _ (hA _ _ (le_of_not_gt h)) ((unit _).mp (hB _ _ (le_of_not_gt e)))
  refine ⟨?_, ?_, ?_⟩
  · intro r l n
    have total (m : SymMono (r+l) n) :
        symFiltDeg r l n m + (∑ i : Fin l, m.val (Fin.natAdd r i)) = n :=
      (Fin.sum_univ_add m.val).symm.trans m.property
    have bound (m : SymMono (r+l) n) : symFiltDeg r l n m ≤ n := by
      have := total m
      omega
    have slice (p : ℕ) (hp : p ≤ n) :
        Nonempty (SymSlice r l n p ≃ SymMono r p × SymMono l (n-p)) := by
      let f : SymSlice r l n p → SymMono r p × SymMono l (n-p) := fun x =>
        (⟨fun i => x.val.val (Fin.castAdd l i), x.property⟩,
         ⟨fun i => x.val.val (Fin.natAdd r i), by
           have h := total x.val
           rw [x.property] at h
           exact (Nat.sub_eq_of_eq_add (h.symm.trans (Nat.add_comm _ _))).symm⟩)
      let g : SymMono r p × SymMono l (n-p) → SymSlice r l n p := fun y =>
        ⟨⟨Fin.append y.1.val y.2.val, by
          rw [Fin.sum_univ_add]
          simp only [Fin.append_left, Fin.append_right, y.1.property, y.2.property]
          omega⟩, by
            unfold symFiltDeg
            simp only [Fin.append_left, y.1.property]⟩
      refine ⟨⟨f,g,fun x => Subtype.ext (Subtype.ext Fin.append_castAdd_natAdd), ?_⟩⟩
      intro y
      exact Prod.ext (Subtype.ext (funext fun i => Fin.append_left _ _ i))
        (Subtype.ext (funext fun i => Fin.append_right _ _ i))
    refine ⟨bound, ?_, ?_⟩
    · intro p hp
      obtain ⟨e⟩ := slice p hp
      exact ⟨e,e.symm,e.left_inv,e.right_inv⟩
    · let d : SymMono (r+l) n → Fin (n+1) := fun m => ⟨_,Nat.lt_succ_of_le (bound m)⟩
      let e : (Σ p : Fin (n+1), {m // d m = p}) ≃
          Σ p : Fin (n+1), SymMono r p.val × SymMono l (n-p.val) :=
        Equiv.sigmaCongrRight fun p =>
          (Equiv.subtypeEquivRight (fun m => show d m = p ↔ symFiltDeg r l n m = p.val from
            Fin.ext_iff)).trans (Classical.choice (slice p.val (Nat.le_of_lt_succ p.isLt)))
      let E := (Equiv.sigmaFiberEquiv d).symm.trans e
      exact ⟨E,E.symm,E.left_inv,E.right_inv⟩
  · intro O u t s G a b c mul swap unit h l r
    refine ⟨fun hc => ⟨?_,?_⟩, fun e => mixed O u t s G a b c mul swap unit h e.1 e.2⟩
    · intro x
      obtain ⟨N,hN⟩ := hc x
      refine ⟨N,fun n hn => (l x n).mp ?_⟩
      simpa only [Nat.sub_self] using (h x n).mp (hN n hn) n le_rfl
    · intro x
      obtain ⟨N,hN⟩ := hc x
      exact ⟨N,fun n hn => (r x n).mp ((h x n).mp (hN n hn) 0 (Nat.zero_le n))⟩
  · intro O u z t s S G V gz vz vs gs mul swap unit sum coh
    have liftG (k : ℕ) (Q : Fin k → O) (x : O) (h : HasFiltration S z k Q x)
        (hq : ∀ i, G (Q i) ∧ V 1 (Q i)) : G x ∧ V 1 x := by
      induction k generalizing x with
      | zero =>
        rw [HasFiltration] at h
        exact h.symm ▸ (show G z ∧ V 1 z from ⟨gz,vz 1 le_rfl⟩)
      | succ k ih =>
        rw [HasFiltration] at h
        obtain ⟨y,hy,hs⟩ := h
        obtain ⟨gy,vy⟩ := ih _ y hy (fun i => hq i.succ)
        exact ⟨gs _ _ _ hs gy (hq 0).1 vy,vs _ _ _ hs 1 le_rfl vy (hq 0).2⟩
    have extA (a x b : O) (ha : IsHartshorneAmple t s G a) (hb : IsHartshorneAmple t s G b)
        (he : IsBundleExt t s S z a x b) : IsHartshorneAmple t s G x := by
      obtain ⟨c,hg,hv⟩ := sum a b
      have hc := mixed O u t s G a b c mul swap unit hg ha hb
      intro y
      obtain ⟨N,hN⟩ := hc y
      obtain ⟨M,hM⟩ := coh c hc y
      refine ⟨N+M, fun n hn => (liftG _ _ _ (he y n) ?_).1⟩
      intro i
      exact ⟨(hg y n).mp (hN n (by omega)) i.val (by omega),
        hv y n 1 le_rfl (hM n (by omega) 1 le_rfl) i.val (by omega)⟩
    constructor
    · intro a x b ha hb he
      have hx := extA a x b ha hb he
      exact ⟨hx,coh x hx⟩
    · intro m hm Q x hq he
      suffices hx : IsHartshorneAmple t s G x from ⟨hx,coh x hx⟩
      cases m with
      | zero => omega
      | succ m =>
        induction m generalizing x with
        | zero =>
          rw [IsIteratedExt] at he
          exact he.symm ▸ hq 0
        | succ m ih =>
          rw [IsIteratedExt] at he
          obtain ⟨a,ha,hs⟩ := he
          exact extA a x _ (ih a (by omega) (fun i => Q i.castSucc) (fun i => hq i.castSucc) ha) (hq _) hs
