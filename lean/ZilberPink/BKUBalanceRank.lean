import ZilberPink.BKUAnchorOptima
import ZilberPink.BKUAnchorResidual

/-!
# Orbit dimension not accounted for by a local Hodge representation

Suppose the represented system has arithmetic special subvarieties.
For nested inputs, growth of the envelope gain on the smaller
input is bounded by the loss of relative orbit dimension. A
sharper identity subtracts the relative loss on the envelopes.
-/

namespace ZilberPink.Coordinates.Variation

open Set
noncomputable section
variable {B : ModelObj} {r s : ℕ} (V : Variation B.M r) (U : Variation B.M s)

def relativeOrbitRank (Y : Subvariety B.X) : ℤ := V.data.a Y - U.data.a Y

variable {V U} (h : V.LocalHodgeRepresentation U)
    (hb : B.M.StableOverAlgebraics) (hu : U.ArithmeticSpecials (B := B))
    {Z Y : Subvariety B.X}

namespace LocalHodgeRepresentation

include h in
theorem relativeOrbitRank_nonneg (Y : Subvariety B.X) : 0 ≤ V.relativeOrbitRank (B := B) U Y :=
  sub_nonneg.mpr (h.orbit_le Y)

include h in
theorem relativeOrbitRank_mono : Monotone (V.relativeOrbitRank (B := B) U) :=
  fun _ _ hle => h.increment B.smooth hle

end LocalHodgeRepresentation

include hu in
theorem ArithmeticSpecials.gain_eq_relative (Y : Subvariety B.X) :
    V.envelopeGain hb Y = V.relativeOrbitRank (B := B) U (hb.envelope Y) - V.relativeOrbitRank (B := B) U Y := by
  unfold envelopeGain relativeOrbitRank
  rw [hu.domain_envelope hb Y]
  omega

namespace LocalHodgeRepresentation

include h hu in
theorem gain_difference_le (hle : Z ≤ Y) :
    V.envelopeGain hb Z - V.envelopeGain hb Y ≤
      V.relativeOrbitRank (B := B) U Y - V.relativeOrbitRank (B := B) U Z := by
  rw [hu.gain_eq_relative hb Z, hu.gain_eq_relative hb Y]
  have he := h.relativeOrbitRank_mono (B := B)
    (hb.envelope_le (hb.envelope_defined Y) (hle.trans (hb.le_envelope Y)))
  omega

include h hu in
theorem optimum_relative_gap {A : Set B.X} (ha : Chow.DefinedOverAlgebraics B.M.chow A)
    (hz : Z ∈ optima V.data.e (inside A)) (hle : Z ≤ Y)
    (hy : Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X))
    (hn : ¬ Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X)) :
    1 ≤ sdim (hb.envelope Z) - sdim Z ∧
      sdim (hb.envelope Z) - sdim Z < V.relativeOrbitRank (B := B) U Y - V.relativeOrbitRank (B := B) U Z := by
  obtain ⟨hd, hg⟩ := V.optimum_envelope_gap hb ha hz hn
  have ht := h.gain_difference_le hb hu hle
  unfold envelopeGain at ht
  rw [(hb.envelope_eq_iff Y).mpr hy, sub_self, sub_zero] at ht
  omega

include h hb hu in
theorem optimum_defined_of_relative_one
    (hy : Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X))
    (hz : Z ∈ optima V.data.e (inside (Y : Set B.X)))
    (hr : V.relativeOrbitRank (B := B) U Y - V.relativeOrbitRank (B := B) U Z ≤ 1) :
    Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) := by
  by_contra hn
  obtain ⟨hd, he⟩ := h.optimum_relative_gap hb hu hy hz hz.1 hy hn
  omega

include h hb hu in
theorem optima_eq_of_relative_one
    (hy : Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X))
    (hr : V.relativeOrbitRank (B := B) U Y ≤ 1) :
    optima V.data.e (inside (Y : Set B.X)) = optima V.data.e (B.M.arithmeticInside (Y : Set B.X)) := by
  rw [V.arithmetic_optima_eq hb hy]
  refine Set.Subset.antisymm ?_ (fun _ hz => hz.1)
  intro Z hz
  have hp := h.relativeOrbitRank_nonneg (B := B) Z
  exact ⟨hz, h.optimum_defined_of_relative_one hb hu hy hz (by omega)⟩

end LocalHodgeRepresentation
end
end ZilberPink.Coordinates.Variation
