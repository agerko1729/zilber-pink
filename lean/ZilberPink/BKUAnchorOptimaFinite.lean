import ZilberPink.BKUAnchorOptima
import ZilberPink.CMHeightOptimal
import ZilberPink.RationalSweepWhole

/-!
# Testing arithmetic finiteness using complex optima

For a fixed variation on a stable model, the arithmetic competitor
test on every closed input is equivalent to counting arithmetic
complex optima on irreducible arithmetic inputs alone.
-/

namespace ZilberPink.Coordinates

open Set
noncomputable section

namespace CMSweep

variable {B : ModelObj} {r : ℕ}

theorem arithmeticCompetitors_iff_complex (hb : B.M.StableOverAlgebraics) (V : Variation B.M r) :
    ArithmeticCompetitors V ↔ ∀ Y : Subvariety B.X, Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X) →
      {Z ∈ optima V.data.e (inside (Y : Set B.X)) | Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X)}.Finite := by
  constructor
  · intro h Y hY
    rw [← V.arithmetic_optima_eq hb hY]
    exact h _ Y.isClosed
  intro h A hA
  obtain ⟨F,hF,hsub,hcover⟩ := hb.finite_arithmetic_components hA
  let U := fun Y : Subvariety B.X => optima V.data.e (B.M.arithmeticInside (Y : Set B.X))
  have hf : (⋃ Y ∈ F, U Y).Finite := by
    refine hF.biUnion fun Y hY => ?_
    unfold U
    rw [V.arithmetic_optima_eq hb (hsub hY).2]
    exact h Y (hsub hY).2
  apply hf.subset
  intro Z hZ
  obtain ⟨Y,hY,hle⟩ := hcover Z hZ.1
  refine mem_iUnion₂.mpr ⟨Y,hY,⟨hle,hZ.1.2⟩,?_⟩
  exact fun T hT => hZ.2 T ⟨hT.1.trans (hsub hY).1,hT.2⟩

end CMSweep

theorem RationalSweep.arithmeticTest_iff_complex :
    RationalSweep.ArithmeticTest ↔ ∀ B : ModelObj, B.M.StableOverAlgebraics →
      ∀ (r : ℕ) (V : Variation B.M r) (Y : Subvariety B.X), Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X) →
        {Z ∈ optima V.data.e (inside (Y : Set B.X)) | Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X)}.Finite := by
  rw [RationalSweep.arithmeticTest_iff_competitors]
  exact ⟨fun h B hb r V => (CMSweep.arithmeticCompetitors_iff_complex hb V).mp (h B hb r V),
    fun h B hb r V => (CMSweep.arithmeticCompetitors_iff_complex hb V).mpr (h B hb r V)⟩

end
end ZilberPink.Coordinates
