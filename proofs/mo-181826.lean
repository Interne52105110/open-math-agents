import OMAStatements.S_mo_181826
import Mathlib

/-!
Crossing is additive over a concatenation when the second word has even counts. Take the word made
of the blocks c,d,c,d for every edge (c, d), followed by the blocks x,x for every label x. Every block
is a doubled word, so every letter occurs an even number of times and every label occurs. A block
c,d,c,d with c < d contributes 1 to crossing a b (a < b) exactly when (a, b) = (c, d), and a block x,x
contributes 0, so the crossing values form the indicator of the edge set.
-/

open OMA.S_mo_181826 in
theorem OMA.solution : type_of% @OMA.S_mo_181826.main := by
  intro n edges hedges
  have hpar_app : ∀ (a : Fin n) (w1 w2 : List (Fin n)),
      parity a (w1 ++ w2) = parity a w1 + parity a w2 := by
    intro a w1 w2
    rw [parity, parity, parity, List.count_append, Nat.cast_add]
  have hpar_dbl : ∀ (a : Fin n) (l : List (Fin n)), parity a (l ++ l) = 0 := by
    intro a l
    rw [hpar_app]
    exact CharTwo.add_self_eq_zero _
  have hcr_app : ∀ (a b : Fin n) (w1 w2 : List (Fin n)), parity a w2 = 0 →
      crossing a b (w1 ++ w2) = crossing a b w1 + crossing a b w2 := by
    intro a b w1 w2 h2
    induction w1 with
    | nil => simp [crossing]
    | cons x w1 ih =>
      simp only [List.cons_append, crossing, ih, hpar_app, h2, add_zero, add_assoc]
  have hpar_fm : ∀ (a : Fin n) {β : Type} (L : List β) (h : β → List (Fin n)),
      parity a (L.flatMap (fun y => h y ++ h y)) = 0 := by
    intro a β L h
    induction L with
    | nil => simp [parity]
    | cons y L ih => rw [List.flatMap_cons, hpar_app, ih, hpar_dbl, add_zero]
  have hcr_fm : ∀ (a b : Fin n) {β : Type} (L : List β) (h : β → List (Fin n)),
      crossing a b (L.flatMap (fun y => h y ++ h y)) =
        (L.map (fun y => crossing a b (h y ++ h y))).sum := by
    intro a b β L h
    induction L with
    | nil => simp [crossing]
    | cons y L ih =>
      rw [List.flatMap_cons, hcr_app a b _ _ (hpar_fm a L h), ih, List.map_cons, List.sum_cons]
  have hblk : ∀ a b c d : Fin n, a < b → c < d →
      crossing a b ([c, d] ++ [c, d]) = if a = c ∧ b = d then 1 else 0 := by
    intro a b c d hab hcd
    have e : crossing a b ([c, d] ++ [c, d]) =
        (if c = b then parity a [d, c, d] else 0) + ((if d = b then parity a [c, d] else 0) +
          ((if c = b then parity a [d] else 0) + ((if d = b then parity a [] else 0) + 0))) := rfl
    have p0 : parity a [] = 0 := by simp [parity]
    rw [e, p0]
    by_cases hcb : c = b
    · have hac : a < c := hab.trans_eq hcb.symm
      have had : a < d := hac.trans hcd
      have p1 : parity a [d, c, d] = 0 := by simp [parity, had.ne', hac.ne']
      have p2 : parity a [c, d] = 0 := by simp [parity, had.ne', hac.ne']
      have p3 : parity a [d] = 0 := by simp [parity, had.ne']
      rw [if_pos hcb, if_pos hcb, p1, p2, p3, if_neg (fun h : a = c ∧ b = d => hac.ne h.1)]
      simp
    · by_cases hdb : d = b
      · have had : a < d := hab.trans_eq hdb.symm
        by_cases hac : a = c
        · have p2 : parity a [c, d] = 1 := by
            rw [hac]
            simp [parity, hcd.ne']
          rw [if_neg hcb, if_neg hcb, if_pos hdb, if_pos hdb, p2, if_pos ⟨hac, hdb.symm⟩]
          simp
        · have p2 : parity a [c, d] = 0 := by simp [parity, had.ne', Ne.symm hac]
          rw [if_neg hcb, if_neg hcb, if_pos hdb, if_pos hdb, p2,
            if_neg (fun h : a = c ∧ b = d => hac h.1)]
          simp
      · rw [if_neg hcb, if_neg hcb, if_neg hdb, if_neg hdb,
          if_neg (fun h : a = c ∧ b = d => hdb h.2.symm)]
        simp
  have hsingle : ∀ a b x : Fin n, a < b → crossing a b ([x] ++ [x]) = 0 := by
    intro a b x hab
    have e : crossing a b ([x] ++ [x]) =
        (if x = b then parity a [x] else 0) + ((if x = b then parity a [] else 0) + 0) := rfl
    have p0 : parity a [] = 0 := by simp [parity]
    rw [e, p0]
    by_cases hxb : x = b
    · have p1 : parity a [x] = 0 := by
        rw [hxb]
        simp [parity, hab.ne']
      rw [p1]
      simp
    · rw [if_neg hxb, if_neg hxb]
      simp
  have hedge : ∀ a b : Fin n, a < b → ∀ L : List (Fin n × Fin n), L.Nodup → (∀ e ∈ L, e.1 < e.2) →
      (L.map (fun e => crossing a b ([e.1, e.2] ++ [e.1, e.2]))).sum =
        if (a, b) ∈ L then 1 else 0 := by
    intro a b hab L
    induction L with
    | nil => simp
    | cons e L ih =>
      intro hnd hlt
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.sum_cons, hblk a b e.1 e.2 hab (hlt e List.mem_cons_self),
        ih hnd.2 (fun e' he' => hlt e' (List.mem_cons_of_mem _ he'))]
      by_cases h1 : (a, b) = e
      · subst h1
        simp [hnd.1]
      · have h2 : ¬ (a = e.1 ∧ b = e.2) := fun h => h1 (Prod.ext h.1 h.2)
        rw [if_neg h2, zero_add]
        exact if_congr (List.mem_cons.trans (or_iff_right h1)).symm rfl rfl
  refine ⟨edges.toList.flatMap (fun e : Fin n × Fin n => [e.1, e.2] ++ [e.1, e.2]) ++
    (List.finRange n).flatMap (fun x => [x] ++ [x]), fun a => ⟨?_, ?_⟩, fun a b hab => ?_⟩
  · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨a, List.mem_finRange a, by simp⟩)
  · rw [hpar_app, hpar_fm a _ (fun e : Fin n × Fin n => [e.1, e.2]),
      hpar_fm a _ (fun x : Fin n => [x]), add_zero]
  · rw [hcr_app a b _ _ (hpar_fm a _ (fun x : Fin n => [x])),
      hcr_fm a b _ (fun e : Fin n × Fin n => [e.1, e.2]), hcr_fm a b _ (fun x : Fin n => [x]),
      hedge a b hab edges.toList (Finset.nodup_toList edges)
        (fun e he => hedges e (Finset.mem_toList.1 he)),
      List.sum_eq_zero (fun y hy => by
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
        exact hsingle a b x hab), add_zero]
    exact if_congr Finset.mem_toList rfl rfl
