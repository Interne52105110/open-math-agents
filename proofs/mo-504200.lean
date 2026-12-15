import OMAStatements.S_mo_504200
import Mathlib

/-!
Expand multiplication by an elementary polynomial as a sum of row shifts.
Repeated exponents kill every shift except a prefix followed by a progression.
For shifts of size two each gap gives one adjacent transposition.
The iterated square follows by counting unordered pairs twice.
-/

open OMA.S_mo_504200 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_504200.main := by
  set_option maxHeartbeats 4000000 in
  exact by
    classical
    intro n m hm hn
    dsimp only
    let B := (univ : Finset (Fin n)).powersetCard m
    let L := (range (m+1)).filter fun r => m+r ≤ n
    let A := fun r => alternant n (fun i => shape m r i.val)
    have memL (r) : r ∈ L ↔ r ≤ m ∧ m+r ≤ n := by simp [L]
    have memB (s) : s ∈ B ↔ s.card = m := by simp [B, mem_powersetCard]
    have pairs {α : Type} (s : Finset α) (f : α → Poly n) :
        2 * (∑ t ∈ s.powersetCard 2, ∏ i ∈ t, f i) =
        (∑ i ∈ s, f i)^2 - ∑ i ∈ s, (f i)^2 := by
      induction s using Finset.induction_on with
      | empty => rw [powersetCard_eq_empty.mpr (by simp)]; simp
      | @insert a s ha ih =>
        have inj : Set.InjOn (insert a) (↑(s.powersetCard 1) : Set (Finset α)) := by
          intro u hu v hv e
          have h1 : a ∉ u := fun h => ha ((mem_powersetCard.mp hu).1 h)
          have h2 : a ∉ v := fun h => ha ((mem_powersetCard.mp hv).1 h)
          simpa [h1,h2] using congrArg (fun t : Finset α => t.erase a) e
        have dis : Disjoint (s.powersetCard 2) ((s.powersetCard 1).image (insert a)) := by
          rw [disjoint_left]
          intro t ht he
          obtain ⟨u, _, rfl⟩ := mem_image.mp he
          exact ha ((mem_powersetCard.mp ht).1 (mem_insert_self ..))
        rw [powersetCard_succ_insert ha 1, sum_union dis, sum_image inj, powersetCard_one,
          sum_map, sum_insert ha, sum_insert ha]
        have hsum : (∑ x ∈ s, ∏ i ∈ ({a,x} : Finset α), f i) =
            f a * ∑ x ∈ s, f x := by
          rw [mul_sum]
          refine sum_congr rfl fun x hx => ?_
          have hax : a ≠ x := by rintro rfl; contradiction
          simp [prod_insert, hax]
        dsimp only [Function.Embedding.coeFn_mk]
        rw [hsum]
        linear_combination ih
    refine ⟨?_, ?_, ?_⟩
    case refine_3 =>
      let f := fun s : Finset (Fin n) => ∏ i ∈ s, (MvPolynomial.X i : Poly n)
      have h1 := pairs B f
      have h2 := pairs B (fun s => f s ^ 2)
      have h3 := pairs (B.powersetCard 2) (fun q => ∏ s ∈ q, f s)
      have f2 (s : Finset (Fin n)) : f s ^ 2 = ∏ i ∈ s, (MvPolynomial.X i : Poly n)^2 := by
        unfold f
        rw [prod_pow]
      have f4 (s : Finset (Fin n)) : (f s ^ 2)^2 = ∏ i ∈ s, (MvPolynomial.X i : Poly n)^4 := by
        unfold f
        rw [prod_pow, ← pow_mul]
      simp only [f4] at h2
      simp only [f2] at h2
      have fq (q : Finset (Finset (Fin n))) : (∏ s ∈ q, f s)^2 =
          ∏ s ∈ q, ∏ i ∈ s, (MvPolynomial.X i : Poly n)^2 := by
        rw [← prod_pow]
        exact prod_congr rfl fun s _ => f2 s
      simp only [fq] at h3
      simp only [f2] at h1
      unfold doubleWedgeCharacter elementary
      simp only [pow_one]
      unfold f B at h1 h3
      unfold B at h2
      rw [← h1, ← h2]
      linear_combination 4 * h3
    case refine_2 =>
      let I := (range (m+1)).filter fun r => Odd r ∧ m+r ≤ n
      have hi (r) : r ∈ I ↔ r ≤ m ∧ Odd r ∧ m+r ≤ n := by simp [I]
      have one : 1 ∈ I := (hi _).mpr ⟨hm, odd_one, hn⟩
      constructor
      · intro h
        by_contra! hbig
        have three : 3 ∈ I := (hi _).mpr ⟨by omega, by decide, by omega⟩
        change I.card = 1 at h
        obtain ⟨a, ha⟩ := card_eq_one.mp h
        rw [ha, mem_singleton] at one three
        omega
      · intro h
        change I.card = 1
        apply card_eq_one.mpr
        refine ⟨1, ?_⟩
        ext r
        rw [mem_singleton]
        constructor
        · intro hr
          obtain ⟨h0, ⟨j,hj⟩, h1⟩ := (hi r).mp hr
          omega
        · rintro rfl
          exact one
    clear pairs
    let shift := fun (w : Fin n → ℕ) (d : ℕ) (s : Finset (Fin n)) (i : Fin n) =>
      w i + if i ∈ s then d else 0
    have expand (w : Fin n → ℕ) (d : ℕ) :
        alternant n w * elementary n m d =
        ∑ s ∈ B, alternant n (shift w d s) := by
      let mat : (Fin n → ℕ) → Matrix (Fin n) (Fin n) (Poly n) :=
        fun u i j => MvPolynomial.X j ^ (u i + (n-1-i.val))
      change (mat w).det * (∑ s ∈ B, ∏ j ∈ s, (MvPolynomial.X j : Poly n)^d) =
        ∑ s ∈ B, (mat (shift w d s)).det
      simp only [Matrix.det_apply']
      rw [sum_mul, sum_comm (s := B)]
      refine sum_congr rfl fun σ _ => ?_
      have inj : Function.Injective (Finset.image σ) := image_injective σ.injective
      have e : B.image (Finset.image σ) = B := by
        apply eq_of_subset_of_card_le
        · intro t ht
          obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
          rw [memB, card_image_of_injective _ σ.injective]
          exact (memB s).mp hs
        rw [card_image_of_injective _ inj]
      rw [mul_sum]
      conv_rhs => rw [← e, sum_image inj.injOn]
      refine sum_congr rfl fun s _ => ?_
      rw [mul_assoc, ← prod_ite_mem_eq s (fun i => (MvPolynomial.X i : Poly n)^d),
        ← prod_mul_distrib]
      congr 1
      refine prod_congr rfl fun i _ => ?_
      dsimp only [mat,shift]
      have iffmem : σ i ∈ s.image σ ↔ i ∈ s := by
        constructor
        · intro h
          obtain ⟨j,hj,he⟩ := mem_image.mp h
          rwa [← σ.injective he]
        exact fun hi => mem_image_of_mem σ hi
      simp only [iffmem]
      split <;> simp [← pow_add, add_right_comm]
    have clash (w : Fin n → ℕ) (i j : Fin n) (h : i ≠ j)
        (e : w i + (n-1-i.val) = w j + (n-1-j.val)) : alternant n w = 0 := by
      apply Matrix.det_zero_of_row_eq h
      funext x
      simp only [e]
    let P := fun i : Fin n => if i.val < m then 1 else 0
    have initial : alternant n (fun _ => 0) * elementary n m 1 = alternant n P := by
      rw [expand]
      let t := Finset.Iio (⟨m,hn⟩ : Fin n)
      have ht : t.card = m := by simp [t]
      rw [sum_eq_single_of_mem t ((memB _).mpr ht)]
      · congr 1
        funext i
        simp [shift, P, t, Fin.lt_def]
      intro s hs hne
      by_contra nz
      have down (j : ℕ) (hj : j < n) (h : (⟨j,hj⟩ : Fin n) ∈ s) :
          ∀ i : Fin n, i.val ≤ j → i ∈ s := by
        induction j with
        | zero =>
          intro i hi
          rwa [show i = ⟨0,hj⟩ from Fin.ext (show i.val = 0 by omega)]
        | succ j ih =>
          intro i hi
          by_cases eq : i.val = j+1
          · rwa [show i = ⟨j+1,hj⟩ from Fin.ext eq]
          have hj' : j < n := by omega
          apply ih hj' _ i (by omega)
          by_contra hh
          apply nz
          apply clash _ ⟨j,hj'⟩ ⟨j+1,hj⟩ (by simp)
          simp only [shift, h, hh, if_true, if_false]
          omega
      apply hne
      rw [memB] at hs
      by_cases sub : s ⊆ t
      · exact eq_of_subset_of_card_le sub (by omega)
      obtain ⟨x,hx,hxt⟩ := not_subset.mp sub
      apply Eq.symm
      apply eq_of_subset_of_card_le _ (by omega)
      intro i hi
      apply down x.val x.isLt hx
      simp [t, Fin.lt_def] at hi hxt
      omega
    let pos := fun (d k j : ℕ) => if j < k then j else
      if d = 1 then m + (j-k) else k+1+2*(j-k)
    have pinj (d k : ℕ) (hk : k ≤ m) : Function.Injective (pos d k) := by
      intro x y e
      unfold pos at e
      split_ifs at e <;> omega
    let T := fun (d r : ℕ) => univ.filter fun i : Fin n =>
      i.val ∈ (range m).image (pos d (m-r))
    have memT (d r : ℕ) (hr : r ≤ m) (i : Fin n) : i ∈ T d r ↔
        i.val < m-r ∨ (if d = 1 then m ≤ i.val ∧ i.val < m+r
          else m-r ≤ i.val ∧ i.val < m-r+2*(m-(m-r)) ∧ (i.val-(m-r))%2 = 1) := by
      simp only [T, mem_filter, mem_univ, true_and, mem_image, mem_range]
      · constructor
        · rintro ⟨j,hj,e⟩
          unfold pos at e
          split_ifs at e ⊢ <;> omega
        · intro h
          by_cases hi : i.val < m-r
          · exact ⟨i.val, by omega, by simp [pos,hi]⟩
          by_cases hd : d = 1
          · rw [if_pos hd] at h
            refine ⟨i.val-r, by omega, ?_⟩
            unfold pos
            split_ifs <;> omega
          · rw [if_neg hd] at h
            refine ⟨m-r + (i.val-(m-r))/2, by omega, ?_⟩
            unfold pos
            split_ifs <;> omega
    have good (d r : ℕ) (hr : r ∈ L) : T d r ∈ B := by
      obtain ⟨hr, hnr⟩ := (memL _).mp hr
      rw [memB, ← card_image_of_injective (T d r) Fin.val_injective]
      have eq : (T d r).image Fin.val = (range m).image (pos d (m-r)) := by
        ext x
        constructor
        · intro hx
          obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
          exact (mem_filter.mp hi).2
        · intro hx
          have hxn : x < n := by
            obtain ⟨j,hj,e⟩ := mem_image.mp hx
            rw [mem_range] at hj
            unfold pos at e
            split_ifs at e <;> omega
          exact mem_image.mpr ⟨⟨x,hxn⟩, mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
      rw [eq, card_image_of_injective _ (pinj _ _ (by omega)), card_range]
    have tinj (d : ℕ) : Set.InjOn (T d) L := by
      have sep (r s : ℕ) (hr : r ∈ L) (hs : s ∈ L) (h : r < s) : T d r ≠ T d s := by
        intro e
        have h1 := ((memL _).mp hr).1
        have h2 := ((memL _).mp hs).1
        let i : Fin n := ⟨m-s, by omega⟩
        have hi := (memT d r h1 i).mpr (Or.inl (by dsimp [i]; omega))
        rw [e, memT d s h2] at hi
        dsimp [i] at hi
        split_ifs at hi <;> omega
      intro r hr s hs e
      exact le_antisymm (le_of_not_gt fun h => sep s r hs hr h e.symm)
        (le_of_not_gt fun h => sep r s hr hs h e)
    let W := fun (d : ℕ) (i : Fin n) => if d = 1 then P i else 0
    have classify (d : ℕ) (hd : d = 1 ∨ d = 2) :
        alternant n (W d) * elementary n m d =
        ∑ r ∈ L, alternant n (shift (W d) d (T d r)) := by
      rw [expand]
      trans ∑ s ∈ L.image (T d), alternant n (shift (W d) d s)
      swap
      · exact sum_image (tinj d)
      symm
      apply sum_subset
      · intro s hs
        obtain ⟨r, hr, rfl⟩ := mem_image.mp hs
        exact good d r hr
      intro s hs hnot
      by_contra nz
      clear initial expand good tinj memT
      let U := s.image Fin.val
      have cu : U.card = m := (card_image_of_injective _ Fin.val_injective).trans ((memB s).mp hs)
      have bound (x) (hx : x ∈ U) : x < n := by
        obtain ⟨i,_,rfl⟩ := mem_image.mp hx
        exact i.isLt
      have mu (i : Fin n) : i.val ∈ U ↔ i ∈ s := by
        constructor
        · intro e
          obtain ⟨j,hj,hij⟩ := mem_image.mp e
          rwa [← Fin.ext hij]
        exact fun hi => mem_image_of_mem Fin.val hi
      have step (x : ℕ) (h : d = 2 ∨ x+1 ≠ m) (hx : x+d ∈ U) : x ∈ U := by
        by_contra he
        have hj := bound _ hx
        have hi : x < n := by omega
        have hj' := (mu ⟨x+d,hj⟩).mp hx
        have hi' := mt (mu ⟨x,hi⟩).mpr he
        apply nz
        apply clash _ ⟨x,hi⟩ ⟨x+d,hj⟩ (fun e => by have := congrArg Fin.val e; dsimp at this; omega)
        simp only [shift, hj', hi', if_true, if_false, W, P]
        split_ifs <;> omega
      have ex : ∃ k : ℕ, k = m ∨ k ∉ U := ⟨m, Or.inl rfl⟩
      let k := Nat.find ex
      have hk : k ≤ m := Nat.find_min' ex (Or.inl rfl)
      have pre (i) (hi : i < k) : i ∈ U := by
        by_contra he
        exact Nat.find_min ex hi (Or.inr he)
      have miss : k ∉ U := by
        rcases (show k = m ∨ k ∉ U from Nat.find_spec ex) with eq|e
        · intro h
          have sub : range (k+1) ⊆ U := by
            intro i hi
            rw [mem_range] at hi
            by_cases e : i = k
            · rwa [e]
            exact pre _ (by omega)
          have := card_le_card sub
          rw [card_range] at this
          omega
        exact e
      have skip (j : ℕ) (hj : d = 2 ∨ k+j*d < m) : k+j*d ∉ U := by
        induction j with
        | zero => simpa using miss
        | succ j ih =>
          rw [Nat.succ_mul, ← add_assoc] at hj ⊢
          exact fun e => ih (by omega) (step _ (by omega) e)
      have cover (x) (hx : x ∈ U) : ∃ j, pos d k j = x := by
        by_cases h : x < k
        · exact ⟨x, by simp [pos,h]⟩
        rcases hd with hd|hd
        · have ge : m ≤ x := by
            by_contra! hlt
            have he := skip (x-k) (Or.inr (by rw [hd,mul_one]; omega))
            rw [hd,mul_one, Nat.add_sub_of_le (show k ≤ x by omega)] at he
            contradiction
          refine ⟨k+(x-m), ?_⟩
          unfold pos
          split_ifs <;> omega
        · have odd : (x-k)%2 = 1 := by
            by_contra he
            have hh := skip ((x-k)/2) (Or.inl hd)
            rw [hd, show k+(x-k)/2*2 = x by omega] at hh
            contradiction
          refine ⟨k+(x-k)/2, ?_⟩
          unfold pos
          split_ifs <;> omega
      have prev (j : ℕ) (h : pos d k (j+1) ∈ U) : pos d k j ∈ U := by
        by_cases hj : j < k
        · rw [show pos d k j = j by simp [pos,hj]]
          exact pre _ hj
        have e : pos d k (j+1) = pos d k j + d := by
          unfold pos
          split_ifs <;> omega
        rw [e] at h
        apply step _ _ h
        unfold pos
        split_ifs <;> omega
      have bad : ∃ j, pos d k j ∉ U := by
        refine ⟨n, fun h => ?_⟩
        have := bound _ h
        unfold pos at this
        split_ifs at this <;> omega
      let b := Nat.find bad
      have exactU : U = (range b).image (pos d k) := by
        ext x
        constructor
        · intro hx
          obtain ⟨j,rfl⟩ := cover x hx
          refine mem_image.mpr ⟨j,mem_range.mpr ?_,rfl⟩
          by_contra! hj
          have out (i : ℕ) (hi : b ≤ i) : pos d k i ∉ U := by
            induction i, hi using Nat.le_induction with
            | base => exact Nat.find_spec bad
            | succ i _ ih => exact fun hh => ih (prev i hh)
          exact out j hj hx
        · intro hx
          obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
          exact not_not.mp (Nat.find_min bad (mem_range.mp hj))
      have bm : b = m := by
        rw [exactU,card_image_of_injective _ (pinj d k hk), card_range] at cu
        exact cu
      rw [bm] at exactU
      have last := bound (pos d k (m-1))
        (by rw [exactU]; exact mem_image_of_mem _ (mem_range.mpr (by omega)))
      have lim : m+(m-k) ≤ n := by
        unfold pos at last
        split_ifs at last <;> omega
      apply hnot
      refine mem_image.mpr ⟨m-k, (memL _).mpr ⟨by omega,lim⟩, ?_⟩
      ext i
      rw [← mu, exactU]
      simp only [T, mem_filter, mem_univ, true_and, Nat.sub_sub_self hk]
    have once (r : ℕ) (hr : r ∈ L) :
        alternant n (shift (W 1) 1 (T 1 r)) = A r := by
      have h := ((memL _).mp hr).1
      unfold A
      congr 1
      funext i
      simp only [shift, W, if_true, P, memT 1 r h, shape]
      split_ifs <;> omega
    have twice (r : ℕ) (hr : r ∈ L) :
        alternant n (shift (W 2) 2 (T 2 r)) = (-1 : Poly n)^r * A r := by
      obtain ⟨h,hrn⟩ := (memL _).mp hr
      let k := m-r
      let v := fun (j : ℕ) (i : Fin n) =>
        if i.val < k then 2 else if i.val < k+2*j then 1 else
          if i.val < m+r ∧ (i.val-k)%2 = 1 then 2 else 0
      have start : shift (W 2) 2 (T 2 r) = v 0 := by
        funext i
        simp only [shift, W, memT 2 r h, v, k]
        split_ifs <;> omega
      have finish : A r = alternant n (v r) := by
        unfold A
        congr 1
        funext i
        unfold v k shape
        split_ifs <;> omega
      have swap (j : ℕ) (hj : j < r) : alternant n (v j) = -alternant n (v (j+1)) := by
        have ek : k = m-r := rfl
        let a : Fin n := ⟨k+2*j,by omega⟩
        let b : Fin n := ⟨k+2*j+1,by omega⟩
        have ab : a ≠ b := by simp [a,b]
        let M : Matrix (Fin n) (Fin n) (Poly n) := fun i x =>
          MvPolynomial.X x ^ (v (j+1) i + (n-1-i.val))
        let N : Matrix (Fin n) (Fin n) (Poly n) := fun i x =>
          MvPolynomial.X x ^ (v j i + (n-1-i.val))
        have e : N =
            M.submatrix (Equiv.swap a b) id := by
          funext i x
          simp only [M, N]
          congr 1
          by_cases ia : i = a
          · rw [ia,Equiv.swap_apply_left]
            dsimp only [v,a,b]
            split_ifs <;> omega
          by_cases ib : i = b
          · rw [ib,Equiv.swap_apply_right]
            dsimp only [v,a,b]
            split_ifs <;> omega
          rw [Equiv.swap_apply_of_ne_of_ne ia ib]
          have na : i.val ≠ k+2*j := fun eq => ia (Fin.ext eq)
          have nb : i.val ≠ k+2*j+1 := fun eq => ib (Fin.ext eq)
          unfold v
          split_ifs <;> omega
        change N.det = -M.det
        rw [e, Matrix.det_permute, Equiv.Perm.sign_swap ab]
        change ((↑(-1 : ℤˣ) : ℤ) : Poly n) * M.det = -M.det
        simp
      rw [start,finish]
      have aux (j : ℕ) (hj : j ≤ r) :
          alternant n (v 0) = (-1 : Poly n)^j * alternant n (v j) := by
        induction j with
        | zero => simp
        | succ j ih =>
          rw [ih (by omega), swap j hj, pow_succ]
          ring
      exact aux r le_rfl
    have eq1 : alternant n P * elementary n m 1 = ∑ r ∈ L, A r :=
      (classify 1 (Or.inl rfl)).trans (sum_congr rfl once)
    have eq2 : alternant n (fun _ => 0) * elementary n m 2 =
        ∑ r ∈ L, (-1 : Poly n)^r * A r :=
      (classify 2 (Or.inr rfl)).trans (sum_congr rfl twice)
    have filt : ((range (m+1)).filter fun r => Odd r ∧ m+r ≤ n) = L.filter Odd := by
      ext r
      simp only [L,mem_filter]
      tauto
    rw [mul_sub, sq, ← mul_assoc, initial, eq1, eq2, ← sum_sub_distrib,
      filt]
    conv_rhs => rw [sum_filter, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rcases Nat.even_or_odd r with he|ho
    · rw [if_neg (Nat.not_odd_iff_even.mpr he), he.neg_one_pow]
      ring
    · rw [if_pos ho, ho.neg_one_pow]
      ring
