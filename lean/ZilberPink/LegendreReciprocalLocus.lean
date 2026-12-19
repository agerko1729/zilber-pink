import ZilberPink.LegendreReciprocalPoints
import ZilberPink.LegendreReciprocalLoops
import ZilberPink.LegendreReciprocalIdentity

/-!
# Numerical point drops on the reciprocal Legendre curve
-/

namespace ZilberPink.Legendre.Reciprocal

open Set Coordinates AffineLine
noncomputable section

def simultaneous := Parameter.simultaneous left right

theorem mem_simultaneous (x : Line) :
    x ∈ simultaneous ↔ coord x ∈ exceptional ∧ F (coord x) ∈ exceptional := Iff.rfl

theorem image_simultaneous : toSquare '' simultaneous = (curve : Set PeriodSquare.Plane) ∩ PeriodSquare.simultaneous := by
  rw [curve_eq_range]
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨⟨t,rfl⟩,ht⟩
  rintro ⟨⟨t,rfl⟩,ht⟩
  exact ⟨t,ht,rfl⟩

theorem numerical_iff (Y : Subvariety Line) :
    Y ∈ system.data.numerical ↔ ∃ x ∈ simultaneous, (Y : Set Line) = {x} := by
  have hm (u : Line) : system.pointOrbitRank u + 2 ≤ system.data.a (whole Line) ↔ u ∈ simultaneous := by
    have he : system.pointOrbitRank u = 0 ↔ u ∈ simultaneous := left.rank_zero_pair right u
    rw [(ranks u).2.2,← he]
    have hn : 0 ≤ system.pointOrbitRank u := Filtered.rank_nonneg _ _
    omega
  rw [system.numerical_curve_iff (sdim_whole _).le (analyticCover _ (whole _))]
  exact exists_congr fun u => (and_congr_right fun _ => hm u).trans and_comm

theorem numerical_locus : locus system.data.numerical = simultaneous := by
  obtain ⟨z,_,_⟩ := two_simultaneous
  exact left.numerical_locus_pair right (ranks z).2.2

theorem not_spread : ¬ system.OrbitSpreadLE univ 1 := by
  intro h
  obtain ⟨z,hz,_⟩ := two_simultaneous
  have he : system.pointOrbitRank z = 0 := (left.rank_zero_pair right _).mpr hz
  have ht := (system.orbitSpreadLE_iff (whole _)).mp h z (mem_univ _)
  rw [he,(ranks z).2.2] at ht
  omega

variable {z : Line} {Γ : Subgroup (RationalChange 4)}
    (hΓ : system.monodromyGroup z ≤ Γ) (hl : system.DomainLevel (smooth _) z Γ)

theorem atypical_of_simultaneous {x : Line} (hx : x ∈ simultaneous) :
    point x ∈ system.atypicalBySheaf (smooth _) hΓ hl := by
  rw [system.atypicalBySheaf_eq,system.atypicalByDimension_eq (smooth _) hΓ hl,
    Variation.chosenCombined,system.chosenImageNumerical_eq,system.imageNumerical_eq_smooth (smooth _)]
  exact Or.inl ((numerical_iff _).mpr ⟨x,hx,rfl⟩)

theorem two_atypical :
    ∃ x y : Line, x ≠ y ∧ point x ∈ system.atypicalBySheaf (smooth _) hΓ hl ∧
      point y ∈ system.atypicalBySheaf (smooth _) hΓ hl := by
  obtain ⟨x,hx,y,hy,he⟩ := two_simultaneous
  exact ⟨x,y,he,atypical_of_simultaneous hΓ hl hx,atypical_of_simultaneous hΓ hl hy⟩

end
end ZilberPink.Legendre.Reciprocal
