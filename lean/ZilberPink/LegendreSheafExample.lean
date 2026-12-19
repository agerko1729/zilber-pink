import ZilberPink.LegendreSlopeLocus
import ZilberPink.IntegralRoundTrip

/-!
# An integral Hodge variation with a nonempty numerical atypical locus
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}

namespace Dilation

open AffineLine
variable {c : ℂ}

abbrev curveModel (c : ℂ) : ModelObj := ⟨Space (poles c),2,model _,smooth _⟩

def integral (h : c ≠ 0) : StalkVariation (curveModel c).M 4 := (system h).toIntegral (smooth _)

theorem integral_ranks (h : c ∉ bad) :
    (integral (nonzero h)).atlas.data.p (whole (curveModel c).X) = 1 ∧
    (integral (nonzero h)).atlas.data.a (whole (curveModel c).X) = 2 ∧
    locus (integral (nonzero h)).atlas.data.numerical = {center (nonzero h)} := by
  unfold integral
  rw [Variation.integral_period,Variation.integral_orbit,Variation.integral_numerical]
  exact ⟨period _,domain h,numerical h⟩

theorem integral_finite (h : c ∉ bad) (z : (curveModel c).X) (Γ : Subgroup (RationalChange 4))
    (hg : (integral (nonzero h)).atlas.monodromyGroup z ≤ Γ)
    (hl : (integral (nonzero h)).atlas.ArithmeticLevel (smooth _) z Γ) :
    center (nonzero h) ∈ locus ((integral (nonzero h)).atlas.atypicalByDimension hg) ∧
      FiniteUnion ((integral (nonzero h)).atlas.atypicalByDimension hg) := by
  let V := system (nonzero h)
  have hk : V.monodromyGroup z ≤ Γ := (V.integral_monodromy (smooth _) z) ▸ hg
  have ht := ((V.integral_level (smooth _) z Γ).mp hl).domain
  rw [show (integral (nonzero h)).atlas.atypicalByDimension hg = V.atypicalByDimension hk from
    V.integral_atypical (smooth _) hg hk hl.domain]
  refine ⟨?_,zilberPink h hk ht⟩
  rw [locus_eq h hk ht]
  exact Or.inl (mem_singleton _)

/-- The rank-four example has positive period dimension smaller than
the domain dimension. Valid arithmetic levels exist, and the full
finite-union statement holds at every one of them. -/
theorem exists_integral :
    ∃ (B : ModelObj) (D : StalkVariation B.M 4) (w : B.X),
      D.weight = 1 ∧ sdim (whole B.X) = 1 ∧
      D.atlas.data.p (whole B.X) = 1 ∧ D.atlas.data.a (whole B.X) = 2 ∧
      locus D.atlas.data.numerical = {w} ∧
      (∀ z, ∃ Γ, D.atlas.monodromyGroup z ≤ Γ ∧ D.atlas.ArithmeticLevel B.smooth z Γ) ∧
      ∀ z Γ (hg : D.atlas.monodromyGroup z ≤ Γ), D.atlas.ArithmeticLevel B.smooth z Γ →
        w ∈ locus (D.atlas.atypicalByDimension hg) ∧ FiniteUnion (D.atlas.atypicalByDimension hg) := by
  obtain ⟨c,h⟩ := exists_good
  let D := integral (nonzero h)
  obtain ⟨hp,ha,hn⟩ := integral_ranks h
  exact ⟨curveModel c,D,center (nonzero h),rfl,sdim_whole _,hp,ha,hn,
    D.atlas.exists_arithmeticLevel (smooth _),integral_finite h⟩

end Dilation
end
end ZilberPink.Legendre
