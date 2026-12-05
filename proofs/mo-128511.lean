import OMAStatements.S_mo_128511
import Mathlib

/-!
Smooth every crossing: the path starting at the boundary input TL follows wires, and at a node
input it continues at the node output of the same index. Whether this path ends at the boundary
output TR is invariant under subdivide, splice and addLoop (hence also their reverses). It does in
r2dLHS and does not in r2dRHS, where it ends at BL.
-/

open OMA.S_mo_128511 in
theorem OMA.solution : type_of% @OMA.S_mo_128511.main := by
  obtain ⟨out, ho1, ho2⟩ : ∃ out : Port → Port, (∀ v i, out (.nodeIn v i) = .nodeOut v i) ∧
      (∀ b, out (.bOut b) = .bOut b) :=
    ⟨fun q => match q with
      | .nodeIn v i => .nodeOut v i
      | q => q, fun _ _ => rfl, fun _ => rfl⟩
  obtain ⟨R, hRel⟩ : ∃ R : Diagram → Port → Port → Prop, ∀ D x y,
      R D x y ↔ isSource D.nodes D.kind x ∧ y = out (D.wire x) :=
    ⟨fun D x y => isSource D.nodes D.kind x ∧ y = out (D.wire x), fun _ _ _ => Iff.rfl⟩
  have srcOut : ∀ (D : Diagram) (w : ℕ) (i : Bool), isSource D.nodes D.kind (.nodeOut w i) ↔
      w ∈ D.nodes ∧ (D.kind w = .strand → i = false) := by
    intro D w i
    simp only [isSource]
    cases D.kind w <;> simp
  have srcTrans : ∀ (D D' : Diagram) (x : Port), isSource D.nodes D.kind x →
      (∀ w i, x = .nodeOut w i → w ∈ D.nodes → w ∈ D'.nodes ∧ D'.kind w = D.kind w) →
      isSource D'.nodes D'.kind x := by
    rintro D D' (_ | _ | _ | ⟨w, i⟩) hx h
    · exact True.intro
    · simp [isSource] at hx
    · simp [isSource] at hx
    · rw [srcOut] at hx ⊢
      obtain ⟨h1, h2⟩ := h w i rfl hx.1
      exact ⟨h1, fun h3 => hx.2 (h2.symm.trans h3)⟩
  have tgtCases : ∀ (D : Diagram) (x : Port), isSource D.nodes D.kind x →
      (∃ b, D.wire x = .bOut b) ∨ (∃ w i, D.wire x = .nodeIn w i ∧ w ∈ D.nodes) := by
    intro D x hx
    have h := D.wire_mem x hx
    generalize D.wire x = q at h ⊢
    rcases q with _ | b | ⟨w, i⟩ | _
    · simp [isTarget] at h
    · exact Or.inl ⟨b, rfl⟩
    · exact Or.inr ⟨w, i, rfl, by simp only [isTarget] at h; exact h.1⟩
    · simp [isTarget] at h
  have hlift : ∀ (D D' : Diagram) (f : Port → Port), f (.bIn .TL) = .bIn .TL →
      f (.bOut .TR) = .bOut .TR →
      (∀ x, isSource D.nodes D.kind x →
        Relation.ReflTransGen (R D') (f x) (f (out (D.wire x)))) →
      Relation.ReflTransGen (R D) (.bIn .TL) (.bOut .TR) →
      Relation.ReflTransGen (R D') (.bIn .TL) (.bOut .TR) := by
    intro D D' f h1 h2 hs hI
    have key : ∀ y, Relation.ReflTransGen (R D) (.bIn .TL) y →
        Relation.ReflTransGen (R D') (f (.bIn .TL)) (f y) := by
      intro y hy
      induction hy with
      | refl => exact .refl
      | tail _ hab ih =>
        obtain ⟨hx, rfl⟩ := (hRel _ _ _).1 hab
        exact ih.trans (hs _ hx)
    have := key _ hI
    rwa [h1, h2] at this
  have key : ∀ D₁ D₂, Move D₁ D₂ →
      (Relation.ReflTransGen (R D₁) (.bIn .TL) (.bOut .TR) ↔
        Relation.ReflTransGen (R D₂) (.bIn .TL) (.bOut .TR)) := by
    intro _ _ hm
    induction hm with
    | subdivide D₁ D₂ u a hu ha hn hk hkw hwa hwu hw =>
      have hm1 : ∀ w ∈ D₁.nodes, w ∈ D₂.nodes ∧ D₂.kind w = D₁.kind w := fun w hwm =>
        ⟨by rw [hn]; exact Finset.mem_insert_of_mem hwm, hkw w hwm⟩
      have hne1 : ∀ z, isSource D₁.nodes D₁.kind z → out (D₁.wire z) ≠ .nodeOut u false := by
        intro z hz
        rcases tgtCases D₁ z hz with ⟨b, hb⟩ | ⟨w, i, hb, hwm⟩ <;> rw [hb]
        · simp [ho2]
        · rw [ho1]
          intro h
          rw [Port.nodeOut.injEq] at h
          exact hu (h.1 ▸ hwm)
      constructor
      · intro hI
        refine hlift D₁ D₂ (fun p => p) rfl rfl ?_ hI
        intro x hx
        by_cases hxa : x = a
        · rw [hxa]
          exact .head ((hRel D₂ a (.nodeOut u false)).2
            ⟨srcTrans D₁ D₂ a ha (fun w _ _ hwm => hm1 w hwm), by rw [hwa, ho1]⟩)
            (.single ((hRel D₂ (.nodeOut u false) (out (D₁.wire a))).2
              ⟨(srcOut D₂ u false).2 ⟨by rw [hn]; exact Finset.mem_insert_self _ _, fun _ => rfl⟩,
                by rw [hwu]⟩))
        · exact .single ((hRel D₂ x (out (D₁.wire x))).2
            ⟨srcTrans D₁ D₂ x hx (fun w _ _ hwm => hm1 w hwm), by rw [hw x hx hxa]⟩)
      · intro hI
        obtain ⟨ψ, hψ1, hψ2⟩ : ∃ ψ : Port → Port, ψ (.nodeOut u false) = out (D₁.wire a) ∧
            ∀ p, p ≠ .nodeOut u false → ψ p = p :=
          ⟨fun p => if p = .nodeOut u false then out (D₁.wire a) else p, if_pos rfl,
            fun _ hp => if_neg hp⟩
        refine hlift D₂ D₁ ψ (hψ2 _ (by simp)) (hψ2 _ (by simp)) ?_ hI
        intro x hx
        by_cases hxu : x = .nodeOut u false
        · rw [hxu, hψ1, hwu, hψ2 _ (hne1 a ha)]
        · rw [hψ2 x hxu]
          by_cases hxa : x = a
          · rw [hxa, hwa, ho1, hψ1]
            exact .single ((hRel D₁ a (out (D₁.wire a))).2 ⟨ha, rfl⟩)
          · have hx1 : isSource D₁.nodes D₁.kind x := srcTrans D₂ D₁ x hx (fun w _ hxw hwm => by
              rw [hn, Finset.mem_insert] at hwm
              rcases hwm with rfl | hwm
              · subst hxw
                rw [srcOut] at hx
                obtain rfl := hx.2 hk
                exact absurd rfl hxu
              · exact ⟨hwm, (hkw w hwm).symm⟩)
            rw [hw x hx1 hxa, hψ2 _ (hne1 x hx1)]
            exact .single ((hRel D₁ x (out (D₁.wire x))).2 ⟨hx1, rfl⟩)
    | splice D₁ D₂ _ v uL uR hv hks hLR hL hR' hn hkL hkR hkw hwire =>
      obtain ⟨fO, hfO⟩ : ∃ f : Port → Port, ∀ p, f p =
          if p = .nodeOut v false then .nodeOut uL false
          else if p = .nodeOut v true then .nodeOut uR false else p :=
        ⟨fun p => if p = .nodeOut v false then .nodeOut uL false
          else if p = .nodeOut v true then .nodeOut uR false else p, fun _ => rfl⟩
      obtain ⟨fI, hfI⟩ : ∃ f : Port → Port, ∀ q, f q =
          if q = .nodeIn v false then .nodeIn uL false
          else if q = .nodeIn v true then .nodeIn uR false else q :=
        ⟨fun q => if q = .nodeIn v false then .nodeIn uL false
          else if q = .nodeIn v true then .nodeIn uR false else q, fun _ => rfl⟩
      obtain ⟨g, hg⟩ : ∃ f : Port → Port, ∀ p, f p =
          if p = .nodeOut uL false then .nodeOut v false
          else if p = .nodeOut uR false then .nodeOut v true else p :=
        ⟨fun p => if p = .nodeOut uL false then .nodeOut v false
          else if p = .nodeOut uR false then .nodeOut v true else p, fun _ => rfl⟩
      have hw : ∀ p, isSource D₁.nodes D₁.kind p → D₂.wire (fO p) = fI (D₁.wire p) := by
        intro p hp
        rw [hfO, hfI]
        exact hwire p hp
      have hK : ∀ x, isSource D₁.nodes D₁.kind x →
          out (fI (D₁.wire x)) = fO (out (D₁.wire x)) := by
        intro x hx
        rcases tgtCases D₁ x hx with ⟨b, hb⟩ | ⟨w, i, hb, -⟩ <;> rw [hb]
        · simp [hfI, hfO, ho2]
        · by_cases hwv : w = v
          · subst v
            cases i <;> simp [hfI, hfO, ho1]
          · simp [hfI, hfO, ho1, hwv]
      have srcF : ∀ x, isSource D₁.nodes D₁.kind x → isSource D₂.nodes D₂.kind (fO x) := by
        rintro (_ | _ | _ | ⟨w, i⟩) hx
        · simp [hfO, isSource]
        · simp [isSource] at hx
        · simp [isSource] at hx
        · rw [srcOut] at hx
          by_cases hwv : w = v
          · subst v
            cases i
            · rw [show fO (.nodeOut w false) = .nodeOut uL false by simp [hfO], srcOut, hn]
              exact ⟨Finset.mem_insert_self _ _, fun _ => rfl⟩
            · rw [show fO (.nodeOut w true) = .nodeOut uR false by simp [hfO], srcOut, hn]
              exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), fun _ => rfl⟩
          · have hwe : w ∈ D₁.nodes.erase v := Finset.mem_erase.2 ⟨hwv, hx.1⟩
            rw [show fO (.nodeOut w i) = .nodeOut w i by simp [hfO, hwv], srcOut, hn]
            exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwe),
              fun h => hx.2 ((hkw w hwe).symm.trans h)⟩
      have gf : ∀ x, isSource D₁.nodes D₁.kind x → g (fO (out (D₁.wire x))) = out (D₁.wire x) := by
        intro x hx
        rcases tgtCases D₁ x hx with ⟨b, hb⟩ | ⟨w, i, hb, hwm⟩ <;> rw [hb]
        · simp [hg, hfO, ho2]
        · rw [ho1]
          by_cases hwv : w = v
          · subst v
            cases i
            · simp [hg, hfO]
            · simp [hg, hfO, hLR.symm]
          · have hwe : w ∈ D₁.nodes.erase v := Finset.mem_erase.2 ⟨hwv, hwm⟩
            have hwL : w ≠ uL := fun h => hL (h ▸ hwe)
            have hwR : w ≠ uR := fun h => hR' (h ▸ hwe)
            simp [hg, hfO, hwv, hwL, hwR]
      have hclaim : ∀ x', isSource D₂.nodes D₂.kind x' →
          ∃ x, isSource D₁.nodes D₁.kind x ∧ fO x = x' ∧ g (fO x) = x := by
        rintro (b | _ | _ | ⟨w, i⟩) hx'
        · exact ⟨.bIn b, True.intro, by simp [hfO], by simp [hg, hfO]⟩
        · simp [isSource] at hx'
        · simp [isSource] at hx'
        · rw [srcOut, hn, Finset.mem_insert, Finset.mem_insert] at hx'
          obtain ⟨hm, hi⟩ := hx'
          rcases hm with rfl | rfl | hwe
          · obtain rfl := hi hkL
            exact ⟨.nodeOut v false, (srcOut D₁ v false).2 ⟨hv, fun _ => rfl⟩, by simp [hfO],
              by simp [hg, hfO]⟩
          · obtain rfl := hi hkR
            exact ⟨.nodeOut v true, (srcOut D₁ v true).2 ⟨hv, fun h => nomatch hks.symm.trans h⟩,
              by simp [hfO], by simp [hg, hfO, hLR.symm]⟩
          · have hwv : w ≠ v := Finset.ne_of_mem_erase hwe
            have hwL : w ≠ uL := fun h => hL (h ▸ hwe)
            have hwR : w ≠ uR := fun h => hR' (h ▸ hwe)
            exact ⟨.nodeOut w i, (srcOut D₁ w i).2 ⟨Finset.mem_of_mem_erase hwe,
              fun h => hi ((hkw w hwe).trans h)⟩, by simp [hfO, hwv], by simp [hg, hfO, hwv, hwL, hwR]⟩
      constructor
      · intro hI
        refine hlift D₁ D₂ fO (by simp [hfO]) (by simp [hfO]) ?_ hI
        intro x hx
        exact .single ((hRel D₂ (fO x) (fO (out (D₁.wire x)))).2
          ⟨srcF x hx, by rw [hw x hx, hK x hx]⟩)
      · intro hI
        refine hlift D₂ D₁ g (by simp [hg]) (by simp [hg]) ?_ hI
        intro x' hx'
        obtain ⟨x, hx, rfl, hgx⟩ := hclaim x' hx'
        rw [hgx, hw x hx, hK x hx, gf x hx]
        exact .single ((hRel D₁ x (out (D₁.wire x))).2 ⟨hx, rfl⟩)
    | addLoop D₁ D₂ u _ hn hk hkw hwu hw =>
      have hm1 : ∀ w ∈ D₁.nodes, w ∈ D₂.nodes ∧ D₂.kind w = D₁.kind w := fun w hwm =>
        ⟨by rw [hn]; exact Finset.mem_insert_of_mem hwm, hkw w hwm⟩
      constructor
      · intro hI
        refine hlift D₁ D₂ (fun p => p) rfl rfl ?_ hI
        intro x hx
        exact .single ((hRel D₂ x (out (D₁.wire x))).2
          ⟨srcTrans D₁ D₂ x hx (fun w _ _ hwm => hm1 w hwm), by rw [hw x hx]⟩)
      · intro hI
        refine hlift D₂ D₁ (fun p => p) rfl rfl ?_ hI
        intro x hx
        by_cases hxu : x = .nodeOut u false
        · rw [hxu, hwu, ho1]
        · have hx1 : isSource D₁.nodes D₁.kind x := srcTrans D₂ D₁ x hx (fun w _ hxw hwm => by
            rw [hn, Finset.mem_insert] at hwm
            rcases hwm with rfl | hwm
            · subst hxw
              rw [srcOut] at hx
              obtain rfl := hx.2 hk
              exact absurd rfl hxu
            · exact ⟨hwm, (hkw w hwm).symm⟩)
          exact .single ((hRel D₁ x (out (D₂.wire x))).2 ⟨hx1, by rw [hw x hx1]⟩)
    | symm _ _ _ ih => exact ih.symm
  intro hreach
  have hpath : ∀ D, Relation.ReflTransGen Move r2dLHS D →
      (Relation.ReflTransGen (R r2dLHS) (.bIn .TL) (.bOut .TR) ↔
        Relation.ReflTransGen (R D) (.bIn .TL) (.bOut .TR)) := by
    intro D h
    induction h with
    | refl => exact Iff.rfl
    | tail _ hm ih => exact ih.trans (key _ _ hm)
  have hL : Relation.ReflTransGen (R r2dLHS) (.bIn .TL) (.bOut .TR) :=
    .head ((hRel r2dLHS (.bIn .TL) (.nodeOut 0 false)).2 ⟨True.intro,
      by rw [show r2dLHS.wire (.bIn .TL) = .nodeIn 0 false from rfl, ho1]⟩)
      (.single ((hRel r2dLHS (.nodeOut 0 false) (.bOut .TR)).2
        ⟨(srcOut r2dLHS 0 false).2 ⟨Finset.mem_insert_self 0 ({1} : Finset ℕ), fun _ => rfl⟩,
          by rw [show r2dLHS.wire (.nodeOut 0 false) = .bOut .TR from rfl, ho2]⟩))
  have hRHS : ∀ y, Relation.ReflTransGen (R r2dRHS) (.bIn .TL) y →
      y = .bIn .TL ∨ y = .bOut .BL := by
    intro y hy
    induction hy with
    | refl => exact Or.inl rfl
    | tail _ hab ih =>
      obtain ⟨hs, rfl⟩ := (hRel _ _ _).1 hab
      rcases ih with rfl | rfl
      · right
        rw [show r2dRHS.wire (.bIn .TL) = .bOut .BL from rfl, ho2]
      · simp [isSource] at hs
  rcases hRHS _ ((hpath _ hreach).1 hL) with h | h <;> cases h
