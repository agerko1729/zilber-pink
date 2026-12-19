import ZilberPink.FrickeQuarter

/-!
# The two generators from the vertical cuts
-/

namespace ZilberPink.Fricke

open Set PathCover Energy.Hermitian Energy.Cut
noncomputable section

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {X : FlatCover F Ω}

private theorem regular (z : ℂ) :
    z ∈ axis.safe points 1 ∩ axis.safe points (-1) ↔ z.re ≠ 0 ∧ z.re ≠ 1 := by
  rw [axis.regular_iff]
  simp [points]

theorem strips [PreconnectedSpace Ω] (hd : RightDeck X) (he : X.base = (points : Set ℂ)ᶜ) :
    ∃ (S T : Sheet X) (m r : F), S.region = axis.safe points 1 ∧ T.region = axis.safe points (-1) ∧
      (∀ z : ℂ, z.re < 0 → X.deck 1 (S.lift z) = T.lift z) ∧
      (∀ z : ℂ, 0 < z.re → z.re < 1 → X.deck m (S.lift z) = T.lift z) ∧
      (∀ z : ℂ, 1 < z.re → X.deck r (S.lift z) = T.lift z) ∧
      Subgroup.closure ({r*m⁻¹,m} : Set F) = ⊤ := by
  have hv := (regular (-1)).mpr (by norm_num)
  obtain ⟨q,hq⟩ := X.onto ⟨-1,he.symm ▸ axis.safe_avoids points 1 hv.1⟩
  have hq' : X.z q = -1 := congrArg Subtype.val hq
  obtain ⟨S,hs,hs'⟩ := axis.exists_sheet X he (s := 1) (h := 1) (by simp [points]) (hq'.symm ▸ hv.1)
  obtain ⟨T,ht,ht'⟩ := axis.exists_sheet X he (s := -1) (h := -1) (by simp [points]) (hq'.symm ▸ hv.2)
  have hn (z : ℂ) (hz : z.re ≠ 0 ∧ z.re ≠ 1) : ∃ a, X.deck a (S.lift z) = T.lift z := by
    obtain ⟨hu,hv⟩ := (regular z).mpr hz
    exact X.transitive _ _ (Subtype.ext ((S.proj _ (hs.symm ▸ hu)).trans (T.proj _ (ht.symm ▸ hv)).symm))
  obtain ⟨m,hm⟩ := hn ((1/2 : ℝ) : ℂ) (by norm_num)
  obtain ⟨r,hr⟩ := hn 2 (by norm_num)
  have hl : X.deck 1 (S.lift (-1)) = T.lift (-1) := by rw [hd.one,← hq',hs',ht']
  have h₁ (z : ℂ) (hz : z.re < 0) : X.deck 1 (S.lift z) = T.lift z := by
    refine axis.shift_eq_on_strip hs ht ?_ hl
    simp only [Axis.SameStrip,points,Finset.mem_insert,Finset.mem_singleton,axis_x]
    rintro p (rfl | rfl) <;> left <;> norm_num <;> linarith
  have h₂ (z : ℂ) (hu : 0 < z.re) (hz : z.re < 1) : X.deck m (S.lift z) = T.lift z := by
    refine axis.shift_eq_on_strip hs ht ?_ hm
    simp only [Axis.SameStrip,points,Finset.mem_insert,Finset.mem_singleton,axis_x]
    rintro p (rfl | rfl)
    · right; norm_num; exact hu
    left; norm_num; exact hz
  have h₃ (z : ℂ) (hz : 1 < z.re) : X.deck r (S.lift z) = T.lift z := by
    refine axis.shift_eq_on_strip hs ht ?_ hr
    simp only [Axis.SameStrip,points,Finset.mem_insert,Finset.mem_singleton,axis_x]
    rintro p (rfl | rfl) <;> right <;> norm_num <;> linarith
  refine ⟨S,T,m,r,hs,ht,h₁,h₂,h₃,?_⟩
  have hcov : X.base ⊆ S.region ∪ T.region := by
    rw [he,hs,ht]
    intro z hz
    rcases le_total 0 z.im with hi | hi
    · exact .inl (safe hz 1 one_ne_zero (by simpa using hi))
    exact .inr (safe hz (-1) (by norm_num) (by simpa using hi))
  let G := Subgroup.closure ({r*m⁻¹,m} : Set F)
  have hm' : m ∈ G := Subgroup.subset_closure (by simp)
  have hr' : r ∈ G := by
    simpa using G.mul_mem (Subgroup.subset_closure (show r*m⁻¹ ∈ ({r*m⁻¹,m} : Set F) by simp)) hm'
  refine top_unique ?_
  rw [← S.transitions_generate T hd hcov (by rw [hs,ht]; exact ⟨-1,hv⟩)]
  refine (Subgroup.closure_le _).mpr ?_
  rintro a ⟨z,hz,ha⟩
  rw [hs,ht,regular] at hz
  rcases lt_or_gt_of_ne hz.1 with h | h
  · rw [hd.free _ (ha.trans (h₁ z h).symm)]; exact G.one_mem
  rcases lt_or_gt_of_ne hz.2 with hj | hj
  · rw [hd.free _ (ha.trans (h₂ z h hj).symm)]; exact hm'
  rw [hd.free _ (ha.trans (h₃ z hj).symm)]; exact hr'

end
end ZilberPink.Fricke
