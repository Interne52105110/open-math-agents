import OMAStatements.S_arxiv_2203_15079
import Mathlib

/-!
The set of divisors that are sums of oriented edge differences contains 0 and is closed under
addition and negation (reverse every edge), hence under integer multiples. By induction on a
walk, every difference of two vertex divisors lies in it. A degree-zero divisor D equals the sum
over v of D v times (v - v₀), so it lies in it as well.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_15079.main := by
  intro V _ _ G hconn D hD
  let P : (V → ℤ) → Prop := fun x => ∃ edges : List (V × V), (∀ e ∈ edges, G.Adj e.1 e.2) ∧
    (edges.map (fun e => OMA.S_arxiv_2203_15079.vertexDivisor e.1 -
      OMA.S_arxiv_2203_15079.vertexDivisor e.2)).sum = x
  have h0 : P 0 := ⟨[], by simp, by simp⟩
  have hadd : ∀ x y, P x → P y → P (x + y) := by
    rintro x y ⟨l1, h1, s1⟩ ⟨l2, h2, s2⟩
    refine ⟨l1 ++ l2, ?_, ?_⟩
    · intro e he
      rcases List.mem_append.1 he with h | h
      exacts [h1 e h, h2 e h]
    · rw [List.map_append, List.sum_append, s1, s2]
  have hswap : ∀ l : List (V × V),
      (l.map ((fun e : V × V => OMA.S_arxiv_2203_15079.vertexDivisor e.1 -
        OMA.S_arxiv_2203_15079.vertexDivisor e.2) ∘ Prod.swap)).sum =
      -(l.map (fun e : V × V => OMA.S_arxiv_2203_15079.vertexDivisor e.1 -
        OMA.S_arxiv_2203_15079.vertexDivisor e.2)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih, Function.comp_apply,
        Prod.fst_swap, Prod.snd_swap]
      abel
  have hneg : ∀ x, P x → P (-x) := by
    rintro x ⟨l, h, s⟩
    refine ⟨l.map Prod.swap, ?_, ?_⟩
    · intro e he
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      exact (h e' he').symm
    · rw [← s, List.map_map, hswap]
  have hsmul : ∀ (n : ℤ) x, P x → P (n • x) := by
    intro n x hx
    induction n using Int.induction_on with
    | zero => rw [zero_smul]; exact h0
    | succ k ih => rw [add_smul, one_smul]; exact hadd _ _ ih hx
    | pred k ih => rw [sub_smul, one_smul, sub_eq_add_neg]; exact hadd _ _ ih (hneg _ hx)
  have hpath : ∀ v w : V, P (OMA.S_arxiv_2203_15079.vertexDivisor v -
      OMA.S_arxiv_2203_15079.vertexDivisor w) := by
    intro v w
    obtain ⟨p⟩ := hconn.preconnected v w
    induction p with
    | nil => rw [sub_self]; exact h0
    | @cons a b c h q ih =>
      have e1 : P (OMA.S_arxiv_2203_15079.vertexDivisor a -
          OMA.S_arxiv_2203_15079.vertexDivisor b) := ⟨[(a, b)], by simpa using h, by simp⟩
      have := hadd _ _ e1 ih
      rwa [sub_add_sub_cancel] at this
  obtain ⟨v0⟩ := hconn.nonempty
  have hD2 : ∑ v, D v • OMA.S_arxiv_2203_15079.vertexDivisor v = D := by
    funext x
    simp [OMA.S_arxiv_2203_15079.vertexDivisor, Finset.sum_apply, Pi.single_apply]
  have hD' : ∑ v, D v • (OMA.S_arxiv_2203_15079.vertexDivisor v -
      OMA.S_arxiv_2203_15079.vertexDivisor v0) = D := by
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_smul, hD, zero_smul, sub_zero, hD2]
  have := Finset.sum_induction (s := Finset.univ) (fun v => D v •
    (OMA.S_arxiv_2203_15079.vertexDivisor v - OMA.S_arxiv_2203_15079.vertexDivisor v0)) P
    hadd h0 (fun v _ => hsmul _ _ (hpath v v0))
  rwa [hD'] at this
