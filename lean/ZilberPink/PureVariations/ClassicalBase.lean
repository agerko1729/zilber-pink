import ZilberPink.PureVariations.RegularGerms
import ZilberPink.SheafComparison.Base

/-!
# Projective presentations of a classical base

The base and its rings of regular germs are defined in
`ZilberPink.PureVariations.RegularGerms`. Here we construct a
presentation and compare the proper period maps and atypical
families for two presentations of the same base.
-/

namespace ZilberPink.Coordinates.PureVariations
open Set Filter Topology
open scoped Topology
noncomputable section

namespace ClassicalBase

theorem exists_presentation (S : ClassicalBase) : Nonempty S.Presentation := by
  obtain ⟨n, f, he, hl, h⟩ := S.quasiprojective
  exact ⟨⟨n, (Ambient.model n).onEmbedding he hl, h⟩⟩

def presentation (S : ClassicalBase) : S.Presentation := Classical.choice S.exists_presentation

namespace Presentation

open MvPolynomial
variable {S T : ClassicalBase} (P : S.Presentation) (Q : T.Presentation)
  {x : S.X} {i : Fin P.n}

/-- Intrinsic regularity is equivalent to chart regularity for any
compatible pair of projective presentations. -/
theorem regular_iff (f : S.X → T.X) :
    S.Regular T f ↔ P.M.RegularInCharts Q.M f := by
  constructor
  · rintro ⟨hc, h⟩ x
    obtain ⟨i, hi⟩ := Segre.exists_nonzero (P.M.nonzero x)
    obtain ⟨j, hj⟩ := Segre.exists_nonzero (Q.M.nonzero (f x))
    have hk (k : Fin Q.n) := (P.mem_stalk_iff hi _).mp (h x _ (Q.coordinate_mem hj k))
    choose p q hpq using hk
    have h₁ : ∀ᶠ y in 𝓝 x, P.M.rep y i ≠ 0 := (P.M.isOpen_chartDomain i).mem_nhds hi
    have h₂ : ∀ᶠ y in 𝓝 x, Q.M.rep (f y) j ≠ 0 :=
      ((Q.M.isOpen_chartDomain j).preimage hc).mem_nhds hj
    have he := h₁.and (h₂.and (eventually_all.mpr hpq))
    obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp he
    exact ⟨U, i, j, p, q, ho, hx, hU⟩
  intro hf
  refine ⟨hf.continuous, fun x g hg => ?_⟩
  obtain ⟨U, i, j, p, q, ho, hx, h⟩ := hf x
  obtain ⟨a, b, hab⟩ := (Q.mem_stalk_iff (h x hx).2.1 g).mp hg
  have hratio (c : MvPolynomial (Fin Q.n) ℂ) :=
    ProjectiveModel.ratio_of_polynomial U (P.M.chart i) (Q.M.chart j ∘ f)
      (fun k => ⟨p k, q k, fun y hy => (h y hy).2.2 k⟩) c
  obtain ⟨A, C, hA⟩ := hratio a
  obtain ⟨B, D, hB⟩ := hratio b
  apply (P.mem_stalk_iff (h x hx).1 _).mpr
  refine ⟨A * D, C * B, ?_⟩
  filter_upwards [ho.mem_nhds hx, (hf.continuous.tendsto x).eventually hab] with y hy he
  obtain ⟨hC, ha⟩ := hA y hy
  obtain ⟨hD, hb⟩ := hB y hy
  simp only [Function.comp_apply] at ha hb ⊢
  have hn : eval (P.M.chart i y) B ≠ 0 := by
    intro hz
    exact he.1 (by rw [hb, hz, zero_div])
  rw [map_mul, map_mul, he.2, ha, hb]
  exact ⟨mul_ne_zero hC hn, by field_simp⟩

/-- Two presentations of the same variety are regularly isomorphic
by the identity on the complex points. -/
def iso (P' : S.Presentation) : ModelObj.RegularIso P.obj P'.obj where
  map := Equiv.refl S.X
  regular := (P.regular_iff P' id).mp S.regular_id
  inverse := (P'.regular_iff P id).mp S.regular_id

variable (P' : S.Presentation)

theorem iso_var (Y : Subvariety S.X) : (P.iso P').var Y = Y := by
  apply SetLike.coe_injective
  exact ((P.iso P').var_image Y).trans (image_id _)

variable {r : ℕ} (V : Variation P'.obj.M r) {z : S.X}
    {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup z ≤ Γ)
local notation "W" => Variation.pullback V (ModelObj.RegularIso.regular (iso P P'))
local notation "hg'" => le_trans (Variation.pullback_monodromyGroup_le V
  (ModelObj.RegularIso.regular (iso P P')) z) hg

theorem proper_iff :
    IsProperMap ((W).hodgePeriodMap hg' P.obj.smooth) ↔
      IsProperMap (V.hodgePeriodMap hg P'.obj.smooth) :=
  (P.iso P').proper_iff V hg

/-- The two atypicality tests define the same family at any common
level containing monodromy, without requiring properness. -/
theorem atypical_eq : BKU.atypical (W) hg' = BKU.atypical V hg := by
  ext Y
  rw [(P.iso P').atypical_iff V hg Y, P.iso_var P' Y]
  rfl

end Presentation
end ClassicalBase
end
end ZilberPink.Coordinates.PureVariations
