import ZilberPink.EllipticFactorDomain
import ZilberPink.EllipticFactorFiber
import ZilberPink.PeriodExcessDrops

/-!
# Special subvarieties of a product with independent elliptic coordinates
-/

namespace ZilberPink.Legendre.Factors

open Set Coordinates AffineLine
noncomputable section

variable {I : Type} [Finite I] {S D : ModelObj} {f : I → S.X → Space twice}
    {g : S.X → D.X} {W : WeightedVariation S.M 1} (P : Parameters W (values f))
    (hg : S.M.RegularInCharts D.M g) (hf : ∀ i, S.M.RegularInCharts line.M (f i))
    (hi : Function.Injective (fun x => (g x,values f x)))
include P hg hf hi

theorem Parameters.dimension_le (Y : Subvariety S.X) :
    sdim Y ≤ sdim (whole D.X) + W.V.data.a Y := by
  obtain ⟨x,_,h,he⟩ := P.domain_pattern hf Y
  rw [he]
  exact h.dimension hi hg hf

variable (hd : sdim (whole S.X) = sdim (whole D.X) + Nat.card I)
include hd

theorem Parameters.full_domain : W.V.data.a (whole S.X) = Nat.card I := by
  have hl := P.dimension_le hg hf hi (whole S.X)
  have hu := P.domain_le_card (whole S.X)
  omega

theorem Parameters.special_iff_dimension (Y : Subvariety S.X) :
    Y ∈ W.V.data.special ↔ sdim Y = sdim (whole D.X) + W.V.data.a Y := by
  constructor
  · intro h
    have he := (W.V.data_bounds S.smooth).codim_le h (le_whole Y)
    change sdim (whole S.X) - sdim Y ≤ W.V.data.a (whole S.X) - W.V.data.a Y at he
    have hl := P.dimension_le hg hf hi Y
    have hu := P.domain_le_card (whole S.X)
    omega
  intro h Z hlt he
  have ha := W.V.domain_eq_smooth S.smooth hlt.le he.symm
  have hu := P.dimension_le hg hf hi Z
  have hl := sdim_strictMono S.smooth.1 hlt
  omega

theorem Parameters.special_iff_pattern (Y : Subvariety S.X) :
    Y ∈ W.V.data.special ↔ ∃ u, Pattern f Y u ∧
      sdim Y = sdim (whole D.X) + (parameterClasses u).ncard := by
  rw [P.special_iff_dimension hg hf hi hd Y]
  constructor
  · intro h
    obtain ⟨x,_,hp,he⟩ := P.domain_pattern hf Y
    rw [he] at h
    exact ⟨_,hp,h⟩
  rintro ⟨u,hp,he⟩
  have hl := P.dimension_le hg hf hi Y
  have hu := P.domain_le_of_pattern hp
  omega

end
end ZilberPink.Legendre.Factors
