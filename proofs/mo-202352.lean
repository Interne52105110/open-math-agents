import OMAStatements.S_mo_202352
import Mathlib

/-!
Part B: a strictly monotone map `r : Fin k → ℕ` satisfies `i ≤ r i`, so in a Young diagram the
cell `(i, j)` lies below `(r i, c j)`. Part A: the image of `P` under `(r, c)` compresses back to
`P` because the rank of `r i` among the values of `r` is `i`; conversely ranks are strictly
increasing on the rows (columns) of `S`, so choosing for each index the row of that rank gives
strictly monotone maps.
-/

theorem OMA.solution : type_of% @OMA.S_mo_202352.main := by
  intro D k l P hT
  unfold OMA.S_mo_202352.ContainsPattern
  have hle : ∀ {m : ℕ} (r : Fin m → ℕ), StrictMono r → ∀ i : Fin m, i.val ≤ r i := by
    intro m r hr
    have key : ∀ n (h : n < m), n ≤ r ⟨n, h⟩ := by
      intro n
      induction n with
      | zero => intro h; omega
      | succ n ih =>
        intro h
        have h1 := ih (by omega)
        have h2 : r ⟨n, by omega⟩ < r ⟨n + 1, h⟩ := hr (Fin.mk_lt_mk.mpr (Nat.lt_succ_self n))
        omega
    intro i
    exact key i.val i.isLt
  have hcell : ∀ i j, (i, j) ∈ P → (i.val, j.val) ∈ OMA.S_mo_202352.toCells P :=
    fun i j h => Finset.mem_image.mpr ⟨(i, j), h, rfl⟩
  have hmono : ∀ (s : Finset ℕ) (x y : ℕ), x ≤ y →
      OMA.S_mo_202352.lineRank s x ≤ OMA.S_mo_202352.lineRank s y := by
    intro s x y hxy
    unfold OMA.S_mo_202352.lineRank
    exact Finset.card_le_card (fun z hz => by
      simp only [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, by omega⟩)
  have hsmono : ∀ (s : Finset ℕ) (x y : ℕ), x ∈ s → x < y →
      OMA.S_mo_202352.lineRank s x < OMA.S_mo_202352.lineRank s y := by
    intro s x y hx hxy
    unfold OMA.S_mo_202352.lineRank
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (fun z hz => by
      simp only [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, by omega⟩)]
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, hxy⟩, by simp⟩
  have hinj : ∀ (s : Finset ℕ) (x y : ℕ), x ∈ s → y ∈ s →
      OMA.S_mo_202352.lineRank s x = OMA.S_mo_202352.lineRank s y → x = y := by
    intro s x y hx hy h
    rcases lt_trichotomy x y with h1 | h1 | h1
    · have := hsmono s x y hx h1
      omega
    · exact h1
    · have := hsmono s y x hy h1
      omega
  have hrank : ∀ {m : ℕ} (r : Fin m → ℕ), StrictMono r → ∀ i : Fin m,
      OMA.S_mo_202352.lineRank (Finset.univ.image r) (r i) = i.val := by
    intro m r hr i
    unfold OMA.S_mo_202352.lineRank
    rw [Finset.filter_image, Finset.card_image_of_injective _ hr.injective,
      ← Fin.card_Iio (b := i)]
    congr 1
    ext a
    simp [hr.lt_iff_lt]
  refine ⟨⟨?_, ?_⟩, fun hY => ⟨?_, ?_⟩⟩
  · rintro ⟨S, hS, hcomp⟩
    have hrow : ∀ i : Fin k, ∃ x ∈ S.image Prod.fst,
        OMA.S_mo_202352.lineRank (S.image Prod.fst) x = i.val := by
      intro i
      obtain ⟨j, hj⟩ := hT.1 i
      have hm := hcell i j hj
      rw [← hcomp] at hm
      obtain ⟨⟨x, y⟩, hxy, heq⟩ := Finset.mem_image.mp hm
      exact ⟨x, Finset.mem_image.mpr ⟨(x, y), hxy, rfl⟩, congrArg Prod.fst heq⟩
    have hcol : ∀ j : Fin l, ∃ y ∈ S.image Prod.snd,
        OMA.S_mo_202352.lineRank (S.image Prod.snd) y = j.val := by
      intro j
      obtain ⟨i, hi⟩ := hT.2 j
      have hm := hcell i j hi
      rw [← hcomp] at hm
      obtain ⟨⟨x, y⟩, hxy, heq⟩ := Finset.mem_image.mp hm
      exact ⟨y, Finset.mem_image.mpr ⟨(x, y), hxy, rfl⟩, congrArg Prod.snd heq⟩
    choose r hrR hrk using hrow
    choose c hcC hck using hcol
    have hrm : StrictMono r := by
      intro i i' hii'
      by_contra hc'
      rw [not_lt] at hc'
      have h1 := hmono (S.image Prod.fst) _ _ hc'
      rw [hrk, hrk] at h1
      have h2 : (i : ℕ) < i' := hii'
      omega
    have hcm : StrictMono c := by
      intro j j' hjj'
      by_contra hc'
      rw [not_lt] at hc'
      have h1 := hmono (S.image Prod.snd) _ _ hc'
      rw [hck, hck] at h1
      have h2 : (j : ℕ) < j' := hjj'
      omega
    refine ⟨r, c, hrm, hcm, fun i j hij => ?_⟩
    have hm := hcell i j hij
    rw [← hcomp] at hm
    obtain ⟨⟨x, y⟩, hxy, heq⟩ := Finset.mem_image.mp hm
    have hx : x = r i := hinj _ _ _ (Finset.mem_image.mpr ⟨(x, y), hxy, rfl⟩) (hrR i)
      (by rw [hrk i]; exact congrArg Prod.fst heq)
    have hy : y = c j := hinj _ _ _ (Finset.mem_image.mpr ⟨(x, y), hxy, rfl⟩) (hcC j)
      (by rw [hck j]; exact congrArg Prod.snd heq)
    rw [← hx, ← hy]
    exact hS hxy
  · rintro ⟨r, c, hr, hc, hP⟩
    have hR : (P.image fun p => (r p.1, c p.2)).image Prod.fst = Finset.univ.image r := by
      ext x
      constructor
      · intro hx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      · intro hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨j, hj⟩ := hT.1 i
        exact Finset.mem_image.mpr ⟨(r i, c j), Finset.mem_image.mpr ⟨(i, j), hj, rfl⟩, rfl⟩
    have hC : (P.image fun p => (r p.1, c p.2)).image Prod.snd = Finset.univ.image c := by
      ext x
      constructor
      · intro hx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
      · intro hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨i, hi⟩ := hT.2 j
        exact Finset.mem_image.mpr ⟨(r i, c j), Finset.mem_image.mpr ⟨(i, j), hi, rfl⟩, rfl⟩
    refine ⟨P.image fun p => (r p.1, c p.2), ?_, ?_⟩
    · intro x hx
      obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hx
      exact hP i j hij
    · unfold OMA.S_mo_202352.compress OMA.S_mo_202352.toCells
      rw [hR, hC, Finset.image_image]
      exact Finset.image_congr (fun p _ => by
        simp only [Function.comp_apply, hrank r hr, hrank c hc])
  · rintro ⟨r, c, hr, hc, hP⟩ x hx
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hx
    exact hY (hP i j hij) (hle r hr i) (hle c hc j)
  · intro hsub
    exact ⟨fun i => i.val, fun j => j.val, Fin.val_strictMono, Fin.val_strictMono,
      fun i j hij => hsub (hcell i j hij)⟩
