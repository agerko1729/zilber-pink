import ZilberPink.PairLossSelect

/-!
# Equality in the bound of two summands per unit of orbit loss

If no smaller set reaches the threshold, a witness of maximum size
breaks up into disjoint pairs. Each pair contributes one unit.
-/

namespace ZilberPink.Coordinates.PairLoss

noncomputable section
variable {α : Type*} [DecidableEq α] {f : Finset α → ℤ} {H : Finset α}
    (hm : Monotone f)
    (ha : ∀ (i : α) (S T : Finset α),
      f (insert i (S ∪ T)) - f (S ∪ T) ≤ (f (insert i S) - f S) + (f (insert i T) - f T))

include hm ha in
private theorem extend_score {S : Finset α} (hs : S ⊆ H) (n : ℕ) (hh : f S + n ≤ f H) :
    ∃ T ⊆ H, T.card ≤ S.card + 2*n ∧ f S + n ≤ f T := by
  induction n with
  | zero => exact ⟨S,hs,by omega,by omega⟩
  | succ n ih =>
    obtain ⟨T,ht,hc,hf⟩ := ih (by omega)
    by_cases h : f S + n < f T
    · exact ⟨T,ht,by omega,by omega⟩
    obtain ⟨i,hi,j,hj,hg⟩ := increase_pair hm ha ht (by omega)
    refine ⟨_,Finset.insert_subset hi (Finset.insert_subset hj ht),?_,by omega⟩
    have := Finset.card_insert_le i (insert j T)
    have := Finset.card_insert_le j T
    omega

/-- All the summands retain their ranks separately. Each is in exactly
one pair losing one, and the remaining pairs lose nothing. -/
structure UnitMatching (f : Finset α → ℤ) (H : Finset α) : Prop where
  single : ∀ i ∈ H, f {i} = 0
  partner : ∀ i ∈ H, ∃ j ∈ H, f {i,j} = 1 ∧ ∀ k ∈ H, k ≠ j → f {i,k} = 0

include hm ha in
private theorem extremal_matching {n : ℕ} (hn : 2 ≤ n) (h₀ : 0 ≤ f ∅)
    (hc : H.card = 2*n) (hh : (n : ℤ) ≤ f H)
    (hmin : ∀ S ⊂ H, f S < n) : UnitMatching f H := by
  have small (S : Finset α) (hs : S ⊆ H) (hk : S.card < 2*n) :
      0 ≤ f S ∧ 2 * f S ≤ S.card := by
    have hne : S ≠ H := fun he => by rw [he,hc] at hk; omega
    have hss : S ⊂ H := lt_of_le_of_ne hs hne
    have hf := hmin S hss
    obtain ⟨T,ht,hm',hh'⟩ := extend_score hm ha hs ((n:ℤ) - f S).toNat (by omega)
    have he : T = H := by
      by_contra hne
      have := hmin T (lt_of_le_of_ne ht hne)
      omega
    rw [he,hc] at hm'
    exact ⟨h₀.trans (hm (Finset.empty_subset S)),by omega⟩
  have single (i : α) (hi : i ∈ H) : f {i} = 0 := by
    obtain ⟨h,h'⟩ := small {i} (Finset.singleton_subset_iff.mpr hi) (by simp; omega)
    simp only [Finset.card_singleton] at h'
    omega
  have pair (i j : α) (hi : i ∈ H) (hj : j ∈ H) : f {i,j} = 0 ∨ f {i,j} = 1 := by
    have hk : ({i,j} : Finset α).card ≤ 2 := Finset.card_insert_le i {j}
    obtain ⟨h,h'⟩ := small {i,j} (by simp [Finset.insert_subset_iff,hi,hj]) (by omega)
    omega
  have triple (i j k : α) (hi : i ∈ H) (hj : j ∈ H) (hk : k ∈ H) : f {i,j,k} ≤ 1 := by
    have hc' : ({j,k} : Finset α).card ≤ 2 := Finset.card_insert_le j {k}
    have := Finset.card_insert_le i ({j,k} : Finset α)
    obtain ⟨_,h'⟩ := small {i,j,k} (by simp [Finset.insert_subset_iff,hi,hj,hk]) (by omega)
    omega
  -- Every vertex has a neighbor of degree one. Otherwise the remainder
  -- is covered by sets on which inserting this vertex costs zero.
  have leaf (i : α) (hi : i ∈ H) :
      ∃ j ∈ H, f {i,j} = 1 ∧ ∀ k ∈ H, k ≠ i → f {j,k} = 0 := by
    by_contra! h
    have cover (j : α) (hj : j ∈ H.erase i) :
        ∃ T ⊆ H.erase i, j ∈ T ∧ f (insert i T) ≤ f T := by
      have hj' := Finset.mem_of_mem_erase hj
      rcases pair i j hi hj' with hp|hp
      · exact ⟨{j},Finset.singleton_subset_iff.mpr hj,by simp,by rw [hp,single j hj']⟩
      obtain ⟨k,hk,hki,hjk⟩ := h j hj' hp
      have he := (pair j k hj' hk).resolve_left hjk
      refine ⟨{j,k},Finset.insert_subset hj (Finset.singleton_subset_iff.mpr
        (Finset.mem_erase.mpr ⟨hki,hk⟩)),by simp,?_⟩
      rw [he]
      exact triple i j k hi hj' hk
    have aux (S : Finset α) (hs : S ⊆ H.erase i) :
        ∃ T ⊆ H.erase i, S ⊆ T ∧ f (insert i T) ≤ f T := by
      induction S using Finset.induction_on with
      | empty => exact ⟨∅,Finset.empty_subset _,Finset.empty_subset _,(single i hi).le.trans h₀⟩
      | @insert j S hj ih =>
        obtain ⟨U,hu,hj',hu'⟩ := cover j (hs (Finset.mem_insert_self ..))
        obtain ⟨T,ht,hs',ht'⟩ := ih ((Finset.subset_insert j S).trans hs)
        have := ha i U T
        exact ⟨U ∪ T,Finset.union_subset hu ht,Finset.insert_subset (Finset.mem_union_left T hj')
          (hs'.trans Finset.subset_union_right),by omega⟩
    obtain ⟨T,ht,ht',hf⟩ := aux (H.erase i) (fun _ hx => hx)
    rw [Finset.Subset.antisymm ht ht',Finset.insert_erase hi] at hf
    have := hmin (H.erase i) (Finset.erase_ssubset hi)
    omega
  refine ⟨single,fun i hi => ?_⟩
  obtain ⟨j,hj,hij,hj'⟩ := leaf i hi
  obtain ⟨k,hk,hjk,hk'⟩ := leaf j hj
  have he : k = i := by
    by_contra h
    rw [hj' k hk h] at hjk
    omega
  exact ⟨j,hj,hij,he ▸ hk'⟩

/-- Count each intact edge twice, once for each endpoint. -/
def matched (f : Finset α → ℤ) (S : Finset α) : Finset α :=
  S.filter fun i => ∃ j ∈ S, f {i,j} = 1

include ha in
private theorem step_matching (h₀ : f ∅ = 0) (h : UnitMatching f H)
    {S : Finset α} (hs : S ⊆ H) {i : α} (hi : i ∈ H) :
    2 * (f (insert i S) - f S) ≤ (matched f (insert i S)).card - ((matched f S).card : ℤ) := by
  by_cases hi' : i ∈ S
  · simp [Finset.insert_eq_of_mem hi']
  obtain ⟨j,hj,hij,hj'⟩ := h.partner i hi
  have sub : matched f S ⊆ matched f (insert i S) := by
    intro k hk
    obtain ⟨hk,l,hl,hkl⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hk,l,Finset.mem_insert_of_mem hl,hkl⟩
  have no (T : Finset α) (ht : T ⊆ H) (hne : j ∉ T) : f (insert i T) ≤ f T := by
    induction T using Finset.induction_on with
    | empty => exact (h.single i hi).le.trans h₀.ge
    | @insert k T hk ih =>
      have hk' := ht (Finset.mem_insert_self ..)
      have hn : k ≠ j := fun he => hne (he ▸ Finset.mem_insert_self k T)
      have := ih ((Finset.subset_insert k T).trans ht) (fun hm' => hne (Finset.mem_insert_of_mem hm'))
      have hh := ha i {k} T
      rw [Finset.singleton_union,hj' k hk' hn,h.single k hk'] at hh
      omega
  by_cases hj'' : j ∈ S
  swap
  · have := no S hs hj''
    have := Finset.card_le_card sub
    omega
  have hg := ha i {j} (S.erase j)
  rw [Finset.singleton_union,Finset.insert_erase hj'',hij,h.single j hj] at hg
  have := no (S.erase j) ((Finset.erase_subset _ _).trans hs) (by simp)
  have hji : f {j,i} = 1 := by rw [Finset.pair_comm,hij]
  have hni : i ∉ insert j (matched f S) := by
    rintro hx
    rcases Finset.mem_insert.mp hx with he|he
    · exact hi' (he.symm ▸ hj'')
    exact hi' (Finset.mem_filter.mp he).1
  have hnj : j ∉ matched f S := by
    intro hx
    obtain ⟨_,l,hl,hjl⟩ := Finset.mem_filter.mp hx
    obtain ⟨k,_,_,hk⟩ := h.partner j hj
    have he : i = k := by
      by_contra hn
      rw [hk i hi hn] at hji
      omega
    subst k
    rw [hk l (hs hl) (fun he => hi' (he ▸ hl))] at hjl
    omega
  have hsub : insert i (insert j (matched f S)) ⊆ matched f (insert i S) :=
    Finset.insert_subset
      (Finset.mem_filter.mpr ⟨Finset.mem_insert_self ..,j,Finset.mem_insert_of_mem hj'',hij⟩)
      (Finset.insert_subset
        (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hj'',i,Finset.mem_insert_self ..,hji⟩) sub)
  have hb := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hni,Finset.card_insert_of_notMem hnj] at hb
  omega

include hm ha in
/-- At the extremal size, the score of *every* subset counts its intact edges. -/
theorem maximal_matching {n : ℕ} (hn : 2 ≤ n) (h₀ : 0 ≤ f ∅)
    (hc : H.card = 2*n) (hh : (n : ℤ) ≤ f H) (hmin : ∀ S ⊂ H, f S < n) :
    UnitMatching f H ∧ f H = n ∧ ∀ S ⊆ H, 2 * f S = (matched f S).card := by
  have h := extremal_matching hm ha hn h₀ hc hh hmin
  have he : f ∅ = 0 := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < H.card by omega)
    exact le_antisymm ((hm (Finset.empty_subset _)).trans (h.single i hi).le) h₀
  have aux (S T : Finset α) (hs : S ⊆ H) (ht : T ⊆ H) :
      2 * (f (S ∪ T) - f S) ≤ (matched f (S ∪ T)).card - ((matched f S).card : ℤ) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih =>
      have ht' := (Finset.subset_insert i T).trans ht
      have := ih ht'
      have := step_matching ha he h (Finset.union_subset hs ht') (ht (Finset.mem_insert_self ..))
      rw [Finset.union_insert]
      omega
  have hu : (matched f H).card ≤ H.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hs (S : Finset α) (ht : S ⊆ H) : 2 * f S = (matched f S).card := by
    have h₁ := aux ∅ S (Finset.empty_subset _) ht
    have h₂ := aux S H ht (fun _ h' => h')
    rw [Finset.empty_union,he] at h₁
    rw [Finset.union_eq_right.mpr ht] at h₂
    omega
  have := hs H (fun _ h' => h')
  exact ⟨h,by omega,hs⟩

end
end ZilberPink.Coordinates.PairLoss

/-!
# Shorter witnesses when some summands cannot make unit jumps
-/

namespace ZilberPink.Coordinates.PairLoss

noncomputable section
variable {α : Type*} [DecidableEq α] {f : Finset α → ℤ} {H : Finset α}
    (hm : Monotone f)
    (ha : ∀ (i : α) (S T : Finset α),
      f (insert i (S ∪ T)) - f (S ∪ T) ≤ (f (insert i S) - f S) + (f (insert i T) - f T))

include hm ha in
/-- Here P marks the factors whose first positive insertion cost after
a zero cost cannot be one. No independence of factors is assumed. -/
theorem minimal_size {n : ℕ} (h₀ : 0 ≤ f ∅) (hh : (n:ℤ) ≤ f H) (hmin : ∀ S ⊂ H, f S < n)
    (P : α → Prop) [DecidablePred P]
    (jump : ∀ i ∈ H, P i → ∀ j ∈ H, ∀ S ⊆ H, f (insert i S) = f S →
      f (insert j S) < f (insert i (insert j S)) → f (insert j S) + 2 ≤ f (insert i (insert j S))) :
    H.card ≤ 2*((n+1)/2) ∨ H.card + (H.filter P).card ≤ 2*n := by
  by_contra! hbig
  have below (S : Finset α) (hs : S ⊆ H) (hk : S.card ≤ 2*((n+1)/2) ∨
      S.card + (S.filter P).card ≤ 2*n) : f S < n := by
    have hn : S ≠ H := by
      intro he
      rw [he] at hk
      omega
    exact hmin S (lt_of_le_of_ne hs hn)
  -- First allow at most two slots for each two units of loss.
  let F := H.powerset.filter (fun S => S.card ≤ 2*((f S).toNat / 2) ∧ f S < n)
  have hF : F.Nonempty := ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
    by simp,below ∅ (Finset.empty_subset _) (Or.inl (by simp))⟩⟩
  obtain ⟨S,hs,hmax⟩ := F.exists_max_image f hF
  obtain ⟨hs,hc,hf⟩ := Finset.mem_filter.mp hs
  have hs' := Finset.mem_powerset.mp hs
  have hpos := h₀.trans (hm (Finset.empty_subset S))
  have cap (i j : α) (hi : i ∈ H) (hj : j ∈ H) : f (insert i (insert j S)) ≤ f S + 1 := by
    by_contra! high
    have ht := Finset.insert_subset hi (Finset.insert_subset hj hs')
    have := Finset.card_insert_le i (insert j S)
    have := Finset.card_insert_le j S
    have hf' := below _ ht (Or.inl (by omega))
    have := hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht,by omega,hf'⟩)
    omega
  -- At later stages a pair increasing the score at T also increases it at S,
  -- by subadditivity. Its gain is at most one, so neither vertex satisfies P.
  let cost (T : Finset α) := T.card + (T.filter P).card
  let G := H.powerset.filter (fun T => S ⊆ T ∧ (cost T:ℤ) ≤ 2 * f T ∧ f T < n)
  have hc' : (cost S:ℤ) ≤ 2 * f S := by
    have := Finset.card_le_card (Finset.filter_subset P S)
    unfold cost
    omega
  have hG : G.Nonempty := ⟨S,Finset.mem_filter.mpr ⟨hs,fun _ h => h,hc',hf⟩⟩
  obtain ⟨T,ht,hmax'⟩ := G.exists_max_image f hG
  obtain ⟨ht,hst,hct,hft⟩ := Finset.mem_filter.mp ht
  have ht' := Finset.mem_powerset.mp ht
  have bound (U : Finset α) (hu : U ⊆ H) (htu : T ⊆ U) (hcU : cost U ≤ cost T + 2) :
      f U ≤ f T := by
    by_contra! high
    have : cost U ≤ 2*n := by omega
    have hf' := below U hu (Or.inr this)
    have := hmax' U (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hu,hst.trans htu,by omega,hf'⟩)
    omega
  have zero (i : α) (hi : i ∈ H) : f (insert i T) = f T := by
    refine le_antisymm (bound _ (Finset.insert_subset hi ht') (Finset.subset_insert ..) ?_)
      (hm (Finset.subset_insert ..))
    have := Finset.card_insert_le i T
    have := Finset.card_insert_le i (T.filter P)
    unfold cost
    rw [Finset.filter_insert]
    split_ifs <;> omega
  have small (i j : α) (hi : i ∈ H) (hj : j ∈ H) (hij : f T < f (insert i (insert j T))) :
      ¬ P i := by
    intro hp
    have hg := jump i hi hp j hj T ht' (zero i hi) ((zero j hj).le.trans_lt hij)
    have ha' := ha i T (insert j S)
    rw [Finset.union_insert,Finset.union_eq_left.mpr hst,zero i hi] at ha'
    have := cap i j hi hj
    have := hm (Finset.subset_insert j S)
    omega
  obtain ⟨i,hi,j,hj,hij⟩ := increase_pair hm ha ht' (hft.trans_le hh)
  have hi' := small i j hi hj hij
  have hj' := small j i hj hi (by rw [Finset.insert_comm]; exact hij)
  apply hij.not_ge (bound _ (Finset.insert_subset hi (Finset.insert_subset hj ht'))
    ((Finset.subset_insert j T).trans (Finset.subset_insert ..)) ?_)
  unfold cost
  rw [Finset.filter_insert,if_neg hi',Finset.filter_insert,if_neg hj']
  have := Finset.card_insert_le i (insert j T)
  have := Finset.card_insert_le j T
  omega

end
end ZilberPink.Coordinates.PairLoss
