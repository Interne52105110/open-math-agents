import OMAStatements.S_arxiv_2203_12077
import Mathlib

/-!
Each of the 32 weights is a concrete number checked by kernel evaluation. The sum over
Bool × Point is expanded into its 32 terms, the weights are substituted and `ring` collects
the monomials.
-/

open OMA.S_arxiv_2203_12077 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_12077.main := by
  intro R _ θ₀ θ₁
  have hz0 : weight (fun _ ↦ false) (true, true, true, true, true) = 8 := by decide +kernel
  have hz1 : weight (fun _ ↦ false) (true, true, true, true, false) = 8 := by decide +kernel
  have hz2 : weight (fun _ ↦ false) (true, true, true, false, true) = 8 := by decide +kernel
  have hz3 : weight (fun _ ↦ false) (true, true, true, false, false) = 8 := by decide +kernel
  have hz4 : weight (fun _ ↦ false) (true, true, false, true, true) = 8 := by decide +kernel
  have hz5 : weight (fun _ ↦ false) (true, true, false, true, false) = 8 := by decide +kernel
  have hz6 : weight (fun _ ↦ false) (true, true, false, false, true) = 8 := by decide +kernel
  have hz7 : weight (fun _ ↦ false) (true, true, false, false, false) = 8 := by decide +kernel
  have hz8 : weight (fun _ ↦ false) (true, false, true, true, true) = 8 := by decide +kernel
  have hz9 : weight (fun _ ↦ false) (true, false, true, true, false) = 8 := by decide +kernel
  have hz10 : weight (fun _ ↦ false) (true, false, true, false, true) = 8 := by decide +kernel
  have hz11 : weight (fun _ ↦ false) (true, false, true, false, false) = 8 := by decide +kernel
  have hz12 : weight (fun _ ↦ false) (true, false, false, true, true) = 8 := by decide +kernel
  have hz13 : weight (fun _ ↦ false) (true, false, false, true, false) = 8 := by decide +kernel
  have hz14 : weight (fun _ ↦ false) (true, false, false, false, true) = 8 := by decide +kernel
  have hz15 : weight (fun _ ↦ false) (true, false, false, false, false) = 16 := by decide +kernel
  have hz16 : weight (fun _ ↦ false) (false, true, true, true, true) = 8 := by decide +kernel
  have hz17 : weight (fun _ ↦ false) (false, true, true, true, false) = 8 := by decide +kernel
  have hz18 : weight (fun _ ↦ false) (false, true, true, false, true) = 8 := by decide +kernel
  have hz19 : weight (fun _ ↦ false) (false, true, true, false, false) = 8 := by decide +kernel
  have hz20 : weight (fun _ ↦ false) (false, true, false, true, true) = 8 := by decide +kernel
  have hz21 : weight (fun _ ↦ false) (false, true, false, true, false) = 8 := by decide +kernel
  have hz22 : weight (fun _ ↦ false) (false, true, false, false, true) = 8 := by decide +kernel
  have hz23 : weight (fun _ ↦ false) (false, true, false, false, false) = 8 := by decide +kernel
  have hz24 : weight (fun _ ↦ false) (false, false, true, true, true) = 8 := by decide +kernel
  have hz25 : weight (fun _ ↦ false) (false, false, true, true, false) = 8 := by decide +kernel
  have hz26 : weight (fun _ ↦ false) (false, false, true, false, true) = 8 := by decide +kernel
  have hz27 : weight (fun _ ↦ false) (false, false, true, false, false) = 8 := by decide +kernel
  have hz28 : weight (fun _ ↦ false) (false, false, false, true, true) = 8 := by decide +kernel
  have hz29 : weight (fun _ ↦ false) (false, false, false, true, false) = 8 := by decide +kernel
  have hz30 : weight (fun _ ↦ false) (false, false, false, false, true) = 8 := by decide +kernel
  have hz31 : weight (fun _ ↦ false) (false, false, false, false, false) = 0 := by decide +kernel
  have ha0 : weight plane₁ (true, true, true, true, true) = 8 := by decide +kernel
  have ha1 : weight plane₁ (true, true, true, true, false) = 8 := by decide +kernel
  have ha2 : weight plane₁ (true, true, true, false, true) = 8 := by decide +kernel
  have ha3 : weight plane₁ (true, true, true, false, false) = 8 := by decide +kernel
  have ha4 : weight plane₁ (true, true, false, true, true) = 8 := by decide +kernel
  have ha5 : weight plane₁ (true, true, false, true, false) = 8 := by decide +kernel
  have ha6 : weight plane₁ (true, true, false, false, true) = 8 := by decide +kernel
  have ha7 : weight plane₁ (true, true, false, false, false) = 8 := by decide +kernel
  have ha8 : weight plane₁ (true, false, true, true, true) = 8 := by decide +kernel
  have ha9 : weight plane₁ (true, false, true, true, false) = 8 := by decide +kernel
  have ha10 : weight plane₁ (true, false, true, false, true) = 8 := by decide +kernel
  have ha11 : weight plane₁ (true, false, true, false, false) = 8 := by decide +kernel
  have ha12 : weight plane₁ (true, false, false, true, true) = 4 := by decide +kernel
  have ha13 : weight plane₁ (true, false, false, true, false) = 4 := by decide +kernel
  have ha14 : weight plane₁ (true, false, false, false, true) = 4 := by decide +kernel
  have ha15 : weight plane₁ (true, false, false, false, false) = 12 := by decide +kernel
  have ha16 : weight plane₁ (false, true, true, true, true) = 8 := by decide +kernel
  have ha17 : weight plane₁ (false, true, true, true, false) = 8 := by decide +kernel
  have ha18 : weight plane₁ (false, true, true, false, true) = 8 := by decide +kernel
  have ha19 : weight plane₁ (false, true, true, false, false) = 8 := by decide +kernel
  have ha20 : weight plane₁ (false, true, false, true, true) = 8 := by decide +kernel
  have ha21 : weight plane₁ (false, true, false, true, false) = 8 := by decide +kernel
  have ha22 : weight plane₁ (false, true, false, false, true) = 8 := by decide +kernel
  have ha23 : weight plane₁ (false, true, false, false, false) = 8 := by decide +kernel
  have ha24 : weight plane₁ (false, false, true, true, true) = 8 := by decide +kernel
  have ha25 : weight plane₁ (false, false, true, true, false) = 8 := by decide +kernel
  have ha26 : weight plane₁ (false, false, true, false, true) = 8 := by decide +kernel
  have ha27 : weight plane₁ (false, false, true, false, false) = 8 := by decide +kernel
  have ha28 : weight plane₁ (false, false, false, true, true) = 12 := by decide +kernel
  have ha29 : weight plane₁ (false, false, false, true, false) = 12 := by decide +kernel
  have ha30 : weight plane₁ (false, false, false, false, true) = 12 := by decide +kernel
  have ha31 : weight plane₁ (false, false, false, false, false) = 4 := by decide +kernel
  have hb0 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (true, true, true, true, true) = 10 := by decide +kernel
  have hb1 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (true, true, true, true, false) = 10 := by decide +kernel
  have hb2 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (true, true, true, false, true) = 10 := by decide +kernel
  have hb3 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (true, true, true, false, false) = 6 := by decide +kernel
  have hb4 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (true, true, false, true, true) = 10 := by decide +kernel
  have hb5 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (true, true, false, true, false) = 10 := by decide +kernel
  have hb6 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (true, true, false, false, true) = 10 := by decide +kernel
  have hb7 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (true, true, false, false, false) = 6 := by decide +kernel
  have hb8 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (true, false, true, true, true) = 10 := by decide +kernel
  have hb9 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (true, false, true, true, false) = 10 := by decide +kernel
  have hb10 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (true, false, true, false, true) = 10 := by decide +kernel
  have hb11 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (true, false, true, false, false) = 6 := by decide +kernel
  have hb12 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (true, false, false, true, true) = 6 := by decide +kernel
  have hb13 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (true, false, false, true, false) = 6 := by decide +kernel
  have hb14 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (true, false, false, false, true) = 6 := by decide +kernel
  have hb15 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (true, false, false, false, false) = 10 := by decide +kernel
  have hb16 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (false, true, true, true, true) = 6 := by decide +kernel
  have hb17 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (false, true, true, true, false) = 6 := by decide +kernel
  have hb18 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (false, true, true, false, true) = 6 := by decide +kernel
  have hb19 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (false, true, true, false, false) = 10 := by decide +kernel
  have hb20 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (false, true, false, true, true) = 6 := by decide +kernel
  have hb21 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (false, true, false, true, false) = 6 := by decide +kernel
  have hb22 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (false, true, false, false, true) = 6 := by decide +kernel
  have hb23 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (false, true, false, false, false) = 10 := by decide +kernel
  have hb24 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (false, false, true, true, true) = 6 := by decide +kernel
  have hb25 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (false, false, true, true, false) = 6 := by decide +kernel
  have hb26 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (false, false, true, false, true) = 6 := by decide +kernel
  have hb27 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (false, false, true, false, false) = 10 := by decide +kernel
  have hb28 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (false, false, false, true, true) = 10 := by decide +kernel
  have hb29 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (false, false, false, true, false) = 10 := by decide +kernel
  have hb30 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (false, false, false, false, true) = 10 := by decide +kernel
  have hb31 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (false, false, false, false, false) = 6 := by decide +kernel
  constructor
  · simp only [thetaOfTranslate, Fintype.sum_prod_type, Fintype.sum_bool, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz7, hz8, hz9, hz10, hz11, hz12, hz13, hz14, hz15, hz16, hz17, hz18, hz19, hz20, hz21, hz22, hz23, hz24, hz25, hz26, hz27, hz28, hz29, hz30, hz31]
    ring
  · simp only [thetaOfTranslate, Fintype.sum_prod_type, Fintype.sum_bool, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20, ha21, ha22, ha23, ha24, ha25, ha26, ha27, ha28, ha29, ha30, ha31, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14, hb15, hb16, hb17, hb18, hb19, hb20, hb21, hb22, hb23, hb24, hb25, hb26, hb27, hb28, hb29, hb30, hb31]
    ring
