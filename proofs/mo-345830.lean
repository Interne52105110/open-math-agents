import OMAStatements.S_mo_345830
import Mathlib

/-!
The filter contains exactly the origin. Summing the constant pairing gives twice the length.
-/

theorem OMA.solution : type_of% @OMA.S_mo_345830.main := by
  intro G D Pic _ K o tr same _ pol z add pair degree square genus sections ho hn hs hp hi hd hz ha ht h2 he hsec hg
  have hf : K.filter (fun g => decide (same g)) = [o] := by
    have aux (l : List G) (h : l.Nodup) :
        l.filter (fun g => decide (same g)) = if o ∈ l then [o] else [] := by
      induction l with
      | nil => simp
      | cons x l ih =>
        obtain ⟨hx,hl⟩ := List.nodup_cons.mp h
        by_cases e : x = o
        · subst x
          simp [hs,ih hl,hx]
        · have hns : ¬ same x := fun h => e (hi _ _ (hp _ h))
          simp [hns,ih hl,Ne.symm e]
    exact (aux K hn).trans (if_pos ho)
  rw [hf,List.length_singleton] at hd
  have aux (l : List G) : pair ((l.map tr).foldr add z) = 2*(l.length:Int) := by
    induction l with
    | nil => simp [hz]
    | cons x l ih =>
      rw [List.map_cons,List.foldr_cons,ha,ht x,h2,ih,List.length_cons]
      omega
  have h := (he hd).trans (aux K)
  have := List.length_pos_of_mem ho
  omega
