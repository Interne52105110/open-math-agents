import OMAStatements.S_arxiv_2607_24637
import Mathlib

/-!
Sums over the fibers of `f` add up to sums over the whole space. This gives nonnegativity and
total mass one for the pushforward, and its stationarity follows by exchanging the order of
summation and using the lumping identity and the stationarity of the original distribution. For a
uniform distribution the fiber sums are fiber cardinalities over the total cardinality, and the
last part is immediate from the uniqueness hypothesis.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_24637.main := by
  intro X Y _ _ _ _ P Q f π _ _ _ hlump hstat μ
  obtain ⟨hπ0, hπ1, hπP⟩ := hstat
  have hμdef : ∀ y, μ y = ∑ x ∈ Finset.univ.filter (fun x => f x = y), π x := fun y => rfl
  have h1 : OMA.S_arxiv_2607_24637.Stationary Q μ := by
    show (∀ y, 0 ≤ μ y) ∧ (∑ y, μ y) = 1 ∧ Matrix.vecMul μ Q = μ
    refine ⟨fun y => ?_, ?_, ?_⟩
    · rw [hμdef]
      exact Finset.sum_nonneg fun x _ => hπ0 x
    · have e : ∑ y, μ y = ∑ x, π x := Finset.sum_fiberwise Finset.univ f π
      rw [e]
      exact hπ1
    · funext y'
      show ∑ y, μ y * Q y y' = μ y'
      have e1 : ∀ y, μ y * Q y y' =
          ∑ x ∈ Finset.univ.filter (fun x => f x = y), π x * Q (f x) y' := by
        intro y
        rw [hμdef, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [(Finset.mem_filter.mp hx).2]
      have e2 : ∑ y, ∑ x ∈ Finset.univ.filter (fun x => f x = y), π x * Q (f x) y' =
          ∑ x, π x * Q (f x) y' :=
        Finset.sum_fiberwise Finset.univ f fun x => π x * Q (f x) y'
      have e3 : ∀ x, π x * Q (f x) y' =
          ∑ z ∈ Finset.univ.filter (fun z => f z = y'), π x * P x z := by
        intro x
        rw [← hlump x y', Finset.mul_sum]
      have e4 : ∀ z, ∑ x, π x * P x z = π z := fun z => congrFun hπP z
      rw [Finset.sum_congr rfl fun y _ => e1 y, e2, Finset.sum_congr rfl fun x _ => e3 x,
        Finset.sum_comm, Finset.sum_congr rfl fun z _ => e4 z]
  refine ⟨h1, ?_, fun ν _ huniq => huniq μ h1⟩
  intro hunif y
  rw [hμdef, Finset.sum_congr rfl fun x _ => hunif x, Finset.sum_const, nsmul_eq_mul,
    div_eq_mul_inv]
