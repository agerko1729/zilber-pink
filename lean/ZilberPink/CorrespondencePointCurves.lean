import ZilberPink.CorrespondencePointArithmetic
import ZilberPink.LegendreAutCurve

/-!
# Special lines and rational correspondence curves in the elliptic square
-/

namespace ZilberPink.Legendre.PeriodSquare

open Set Coordinates AffineLine
noncomputable section

def verticalCurve (x : Space twice) : Subvariety Plane :=
  letI := L.t1
  L.productVariety L (point x) (whole _)

def horizontalCurve (x : Space twice) : Subvariety Plane :=
  letI := L.t1
  L.productVariety L (whole _) (point x)

def SpecialCurve (Y : Subvariety Plane) : Prop :=
  (∃ x : Space twice, coord x ∈ exceptional ∧ Y = verticalCurve x) ∨
  (∃ x : Space twice, coord x ∈ exceptional ∧ Y = horizontalCurve x) ∨
  ∃ G : Graph, G.Rational ∧ Y = G.variety

theorem pairRank_le_one_iff (x y : ℂ) :
    pairRank x y ≤ 1 ↔ x ∈ exceptional ∨ y ∈ exceptional ∨ PeriodMatch x y := by
  unfold pairRank
  split_ifs with h k
  · exact iff_of_true (by decide) (Or.inl h.1)
  · exact iff_of_true le_rfl k
  exact iff_of_false (by decide) k

theorem pointRank_zero_iff (x : Plane) :
    pair.pointOrbitRank x = 0 ↔ coord x.fst ∈ exceptional ∧ coord x.snd ∈ exceptional := by
  change (A.variation.directSum B.variation rfl).pointOrbitRank x = 0 ↔ _
  rw [A.variation.directSum_zero_iff B.variation rfl,A.rank_zero,B.rank_zero]
  rfl

variable {Y : Subvariety Plane}

private theorem curve_of_le_one (hd : 1 ≤ sdim Y) (hr : pair.data.a Y ≤ 1) :
    sdim Y = 1 ∧ Y ∈ smallSpecial := by
  have hn : Y ≠ whole Plane := by intro h; rw [h,domain] at hr; omega
  have hf := sdim_strictMono smooth_plane.1 (lt_of_le_of_ne (le_whole Y) hn)
  rw [dim_plane] at hf
  refine ⟨by omega,?_,hn⟩
  intro Z hlt hg
  have ha := pair.domain_eq_smooth smooth_plane hlt.le hg.symm
  have hZ : Z ≠ whole Plane := by intro h; rw [h,domain] at ha; omega
  have hu := sdim_strictMono smooth_plane.1 (lt_of_le_of_ne (le_whole Z) hZ)
  have hv := sdim_strictMono smooth_plane.1 hlt
  rw [dim_plane] at hu
  omega

theorem SpecialCurve.dimension_special (h : SpecialCurve Y) : sdim Y = 1 ∧ Y ∈ smallSpecial := by
  letI := L.t1
  rcases h with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩ | ⟨G,hr,rfl⟩
  · apply curve_of_le_one
    · rw [verticalCurve,L.sdim_productVariety,sdim_whole]
      exact le_add_of_nonneg_left (Int.natCast_nonneg _)
    obtain ⟨z,hz,he⟩ := (pair.domain_isGreatest (verticalCurve x)).1
    rw [← he,pointRank_eq,show z.fst = x from hz.1,pairRank_le_one_iff]
    exact Or.inl hx
  · apply curve_of_le_one
    · rw [horizontalCurve,L.sdim_productVariety,sdim_whole]
      exact le_add_of_nonneg_right (Int.natCast_nonneg _)
    obtain ⟨z,hz,he⟩ := (pair.domain_isGreatest (horizontalCurve x)).1
    rw [← he,pointRank_eq,show z.snd = x from hz.2,pairRank_le_one_iff]
    exact Or.inr (Or.inl hx)
  exact G.dimension_special hr

theorem exists_specialCurve {z : Plane} (hz : pair.pointOrbitRank z ≤ 1) :
    ∃ Y, SpecialCurve Y ∧ z ∈ (Y : Set Plane) := by
  rw [pointRank_eq,pairRank_le_one_iff] at hz
  rcases hz with h | h | h
  · exact ⟨verticalCurve z.fst,Or.inl ⟨_,h,rfl⟩,rfl,mem_univ _⟩
  · exact ⟨horizontalCurve z.snd,Or.inr (Or.inl ⟨_,h,rfl⟩),mem_univ _,rfl⟩
  obtain ⟨G,hx,hy,hg⟩ := graph_of_match (coord_notMem _) (coord_notMem _) h
  have he : G.center = z := by
    have h₁ : G.center.fst = z.fst := coord_injective hx
    have h₂ : G.center.snd = z.snd := coord_injective hy
    exact ProjectiveModel.Product.ext h₁ h₂
  exact ⟨G.variety,Or.inr (Or.inr ⟨G,hg,rfl⟩),he ▸ G.mem_hull⟩

end
end ZilberPink.Legendre.PeriodSquare
