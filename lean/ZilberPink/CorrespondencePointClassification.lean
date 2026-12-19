import ZilberPink.CorrespondencePointCurves
import ZilberPink.PeriodRationalGeneric
import ZilberPink.SPLoci

/-!
# Classification of special subvarieties of the Legendre square
-/

namespace ZilberPink.Legendre.PeriodSquare

open Set Coordinates AffineLine
noncomputable section

local instance : T1Space Plane := M.t1

variable {Y : Subvariety Plane}

private theorem exists_above_countable {C : Set (Subvariety Plane)} (hc : C.Countable)
    (hh : ∀ x ∈ (Y : Set Plane), ∃ Z ∈ C, x ∈ (Z : Set Plane)) : ∃ Z ∈ C, Y ≤ Z := by
  by_contra! h
  letI := M.locallyCompactSpace_points
  obtain ⟨x,hx,hn⟩ := M.exists_avoiding_countable Y (hc.image (fun Z => (Z : Set Plane))) (by
    rintro _ ⟨Z,hZ,rfl⟩
    exact ⟨Z.isClosed,h Z hZ⟩)
  obtain ⟨Z,hZ,hx'⟩ := hh x hx
  exact hn ⟨(Z : Set Plane),⟨Z,hZ,rfl⟩,hx'⟩

theorem domain_le_one_iff : pair.data.a Y ≤ 1 ↔ ∃ Z, SpecialCurve Z ∧ Y ≤ Z := by
  constructor
  · intro h
    have hc : {Z | SpecialCurve Z}.Countable := countable_smallSpecial.mono fun _ hZ =>
      (SpecialCurve.dimension_special hZ).2
    apply exists_above_countable hc
    intro x hx
    exact exists_specialCurve (((pair.domain_isGreatest Y).2 ⟨x,hx,rfl⟩).trans h)
  rintro ⟨Z,hz,hle⟩
  obtain ⟨_,hZ,hn⟩ := hz.dimension_special
  have h := pair.domain_lt_of_special_smooth smooth_plane hZ (lt_of_le_of_ne (le_whole Z) hn)
  rw [domain] at h
  exact (pair.domain_mono hle).trans (by omega)

def SpecialPoint (Y : Subvariety Plane) : Prop :=
  ∃ z : Plane, coord z.fst ∈ exceptional ∧ coord z.snd ∈ exceptional ∧ Y = point z

theorem domain_zero_iff : pair.data.a Y = 0 ↔ SpecialPoint Y := by
  constructor
  · intro h
    let f : Plane → ℂ × ℂ := fun z => (coord z.fst,coord z.snd)
    have hi : Function.Injective f := fun _ _ he => ProjectiveModel.Product.ext
      (coord_injective (congrArg Prod.fst he)) (coord_injective (congrArg Prod.snd he))
    let T := f ⁻¹' (exceptional ×ˢ exceptional)
    have hc : T.Countable := (countable_exceptional.prod countable_exceptional).preimage hi
    obtain ⟨_,⟨z,hz,rfl⟩,hle⟩ := exists_above_countable (Y := Y) (hc.image point) (by
      intro x hx
      have hn : 0 ≤ pair.pointOrbitRank x := Filtered.rank_nonneg _ _
      have hl := (pair.domain_isGreatest Y).2 ⟨x,hx,rfl⟩
      have he := (pointRank_zero_iff x).mp (le_antisymm (hl.trans_eq h) hn)
      exact ⟨point x,⟨x,he,rfl⟩,rfl⟩)
    obtain ⟨w,hw⟩ := Y.isIrreducible.1
    have he : w = z := hle hw
    exact ⟨z,hz.1,hz.2,le_antisymm hle (singleton_subset_iff.mpr (he ▸ hw))⟩
  rintro ⟨z,h₁,h₂,rfl⟩
  rw [pair.domain_point,pointRank_zero_iff]
  exact ⟨h₁,h₂⟩

theorem SpecialCurve.domain_eq (h : SpecialCurve Y) : pair.data.a Y = 1 := by
  have hu := domain_le_one_iff.mpr ⟨Y,h,le_rfl⟩
  obtain ⟨x,_,he⟩ := (pair.domain_isGreatest Y).1
  have hn : 0 ≤ pair.pointOrbitRank x := Filtered.rank_nonneg _ _
  by_contra hf
  obtain ⟨z,_,_,rfl⟩ := domain_zero_iff.mp (show pair.data.a Y = 0 by omega)
  have hd := h.dimension_special.1
  have hh : sdim (point z) = 0 := plane.point_dim z
  omega

theorem special_iff : Y ∈ pair.data.special ↔ Y = whole Plane ∨ SpecialCurve Y ∨ SpecialPoint Y := by
  constructor
  · intro h
    by_cases hw : Y = whole Plane
    · exact Or.inl hw
    have hd := pair.domain_lt_of_special_smooth smooth_plane h (lt_of_le_of_ne (le_whole Y) hw)
    rw [domain] at hd
    by_cases hz : pair.data.a Y = 0
    · exact Or.inr (Or.inr (domain_zero_iff.mp hz))
    obtain ⟨Z,hZ,hle⟩ := domain_le_one_iff.mp (show pair.data.a Y ≤ 1 by omega)
    have he : Y = Z := by
      by_contra hn
      have hr := pair.domain_lt_of_special_smooth smooth_plane h (lt_of_le_of_ne hle hn)
      rw [hZ.domain_eq] at hr
      obtain ⟨x,_,he⟩ := (pair.domain_isGreatest Y).1
      have hh : 0 ≤ pair.pointOrbitRank x := Filtered.rank_nonneg _ _
      omega
    exact Or.inr (Or.inl (he.symm ▸ hZ))
  rintro (rfl | h | h)
  · exact fun Z hlt _ => hlt.not_ge (le_whole Z)
  · exact h.dimension_special.2.1
  intro Z hlt he
  have ha := pair.domain_eq_smooth smooth_plane hlt.le he.symm
  obtain ⟨z,_,_,rfl⟩ := domain_zero_iff.mp (ha.symm.trans (domain_zero_iff.mpr h))
  have hd := sdim_strictMono smooth_plane.1 hlt
  have hh : sdim (point z) = 0 := plane.point_dim z
  have hn : 0 ≤ sdim Y := Int.natCast_nonneg _
  omega

end
end ZilberPink.Legendre.PeriodSquare
