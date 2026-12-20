import ZilberPink.TriangleCuspOptima

/-!
# What remains at orbit dimension three

On each arithmetic input it suffices to test arithmetic point
drops. No uniformity in the input is required. The condition is
necessary for finiteness of optima even on this individual input.
-/

namespace ZilberPink

open Set Coordinates
noncomputable section

namespace Coordinates.Variation

variable {S : ModelObj} {r : ℕ} (V : Variation S.M r)

def BoundsArithmeticPoints (Y : Subvariety S.X) : Prop :=
  ∃ D : Set S.X, IsClosed D ∧ ¬ (Y : Set S.X) ⊆ D ∧ ∀ x ∈ (Y : Set S.X),
    Chow.DefinedOverAlgebraics S.M.chow {x} → V.pointOrbitRank x < V.data.e Y → x ∈ D

variable {V} {Y : Subvariety S.X}

theorem BoundsDrops.arithmeticPoints (h : V.BoundsDrops Y) : V.BoundsArithmeticPoints Y := by
  letI := S.M.t1
  obtain ⟨D,hD,hd,hsub⟩ := h
  refine ⟨D,hD,hd.not_ge,fun x hx _ ht => hsub (ZilberPink.point x) (singleton_subset_iff.mpr hx) ?_ rfl⟩
  rwa [source_defect_sdim,S.point_dim,sub_zero,V.domain_point]

theorem BoundsPositiveDrops.arithmetic (h : V.BoundsPositiveDrops Y)
    (hp : V.BoundsArithmeticPoints Y) : V.BoundsArithmeticDrops Y := by
  letI := S.M.t1
  obtain ⟨D,hD,hd,hsub⟩ := h
  obtain ⟨E,hE,he,he'⟩ := hp
  let A := D ∪ E
  have ha : IsClosed A ∧ ¬ (Y : Set S.X) ⊆ A := Legendre.TriangleCusp.bounds_join ⟨hD,hd.not_ge⟩ ⟨hE,he⟩
  refine ⟨(Y : Set S.X) ∩ A,Y.isClosed.inter ha.1,lt_of_le_of_ne inter_subset_left
    (fun he => ha.2 (he.ge.trans inter_subset_right)),fun Z hz hh ht x hx => ⟨hz hx,?_⟩⟩
  by_cases hm : 0 < sdim Z
  · exact Or.inl (hsub Z hz hm ht hx)
  have hc : ZilberPink.point x = Z := by
    by_contra hn
    have h' := sdim_strictMono S.smooth.1 (lt_of_le_of_ne (show ZilberPink.point x ≤ Z from singleton_subset_iff.mpr hx) hn)
    rw [S.point_dim] at h'
    exact hm h'
  rw [←hc] at ht hh
  rw [source_defect_sdim,S.point_dim,sub_zero,V.domain_point] at ht
  exact Or.inr (he' x (hz hx) hh ht)

end Coordinates.Variation

namespace Legendre.Factors

open ModelObj AffineLine
variable {I : Type} [Finite I] {S : ModelObj} {f : I → S.X → Space twice} {W : WeightedVariation S.M 1}
    (P : Parameters W (values f)) (hf : ∀ i, S.M.RegularInCharts line.M (f i))
    (hi : Function.Injective (values f)) (hS : S.M.StableOverAlgebraics)
    (he : ∀ (σ : ArithmeticAut) x, values f (hS.act σ x) = σ ∘ values f x)
    {Y : Subvariety S.X}

include P hf hi he in
theorem Parameters.finite_iff_arithmeticPoints (ha : W.V.data.a Y ≤ 3) :
    (optima W.V.data.e (inside (Y : Set S.X))).Finite ↔ W.V.BoundsArithmeticPoints Y := by
  refine ⟨fun h => (Variation.boundsDrops_of_finite h).arithmeticPoints,fun h => ?_⟩
  by_cases hy : Chow.DefinedOverAlgebraics S.M.chow (Y : Set S.X)
  · have ht := (P.positive_drops_of_domain_le_three hf hi ha).arithmetic h
    have hb : W.V.BoundsArithmeticDrops (hS.envelope Y) := by rwa [(hS.envelope_eq_iff Y).mpr hy]
    exact P.finite_optima_of_boundsDrops hf ((P.arithmeticSpecials hS he).of_envelope hS hb) ha
  exact P.finite_nonarithmetic_of_domain_le_three hf hi hS he hy ha

theorem ordinary_finite_iff_arithmeticPoints (k : ℕ) (Y : Subvariety (origin.power line k).X)
    (ha : (origin.joint line standard k).V.data.a Y ≤ 3) :
    (optima (origin.joint line standard k).V.data.e (inside (Y : Set (origin.power line k).X))).Finite ↔
      (origin.joint line standard k).V.BoundsArithmeticPoints Y :=
  (standardParameters.power origin line k).finite_iff_arithmeticPoints
    (external_regular origin line k regular_axis_gain) (values_ordinary_injective k)
    (origin.power_stable line origin_stable stable_line k) (external_act origin line origin_stable stable_line values_axis_act k) ha

end Legendre.Factors
end
end ZilberPink
