import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import ZilberPink.BKUAnchorCentralizerDirections
import ZilberPink.BKUAnchorCentralizerIdentity
import ZilberPink.BKUAnchorSpecials

/-!
# Arithmetic descent from the monodromy centralizer

Any point of the chosen smooth piece suffices. It is enough that
the ambient centralizer has no additional filtration-lowering
directions beyond those already present in the piece's generic
Lie algebra. In particular, a scalar commutant suffices in every
weight.
-/

namespace ZilberPink.Coordinates.Variation

open Set
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (hb : B.M.StableOverAlgebraics)
    {Y : Subvariety B.X} (y : (AnchorSpread.piece B Y).B.X)

local notation "P" => AnchorSpread.piece B Y
local notation "W" => V.pullback (SmoothPiece.regular P)
local notation "z" => SmoothPiece.val P y
local notation "F" => parabolicSpace V.label (V.H z z)
local notation "C" => monodromyCentralizer W y
local notation "G" => lieSpace (V.rational_genericGroup B.smooth z)
local notation "L" => lieSpace (rational_genericGroup W (ModelObj.smooth (SmoothPiece.B P)) y)

theorem domain_envelope_of_centralizer_rank
    (h : Filtered.rank F (G ⊓ C) ≤ Filtered.rank F (L ⊓ C)) :
    V.data.a (hb.envelope Y) = V.data.a Y := by
  have hg := V.envelopeGain_le_centralizer_increment hb y
  exact le_antisymm (sub_nonpos.mp (hg.trans (sub_nonpos.mpr h))) (V.domain_mono (hb.le_envelope Y))

theorem domain_envelope_of_centralizer_parabolic (h : G ⊓ C ≤ F) :
    V.data.a (hb.envelope Y) = V.data.a Y := by
  apply V.domain_envelope_of_centralizer_rank hb y
  rw [Filtered.rank_eq_zero_of_le h]
  exact Filtered.rank_nonneg _ _

theorem domain_envelope_of_scalar_centralizer
    (h : ∀ T ∈ G ⊓ C, ∃ a : ℂ, T = a • (1 : Mat r)) :
    V.data.a (hb.envelope Y) = V.data.a Y := by
  apply V.domain_envelope_of_centralizer_parabolic hb y
  intro T hT
  obtain ⟨a, rfl⟩ := h T hT
  apply Submodule.smul_mem
  intro p v hv
  simpa only [Matrix.one_mulVec] using hv

/-- Irreducibility here concerns the complex Lie algebra of
algebraic monodromy on the smooth piece. -/
theorem domain_envelope_of_irreducible_monodromyLie
    (h : ∀ A : Submodule ℂ (Vec r),
      (∀ T ∈ lie ((W).algebraicMonodromy y), MapsTo T.mulVec A A) → A = ⊥ ∨ A = ⊤) :
    V.data.a (hb.envelope Y) = V.data.a Y := by
  apply V.domain_envelope_of_scalar_centralizer hb y
  intro T hT
  by_cases hd : r = 0
  · subst r
    exact ⟨0, Subsingleton.elim _ _⟩
  letI : NeZero r := ⟨hd⟩
  let f : Module.End ℂ (Vec r) := T.mulVecLin
  obtain ⟨c, hc⟩ := f.exists_eigenvalue
  have ht : f.eigenspace c = ⊤ := by
    refine (h (f.eigenspace c) ?_).resolve_left hc
    intro A hA v hv
    have he : T.mulVec v = c • v := Module.End.mem_eigenspace_iff.mp hv
    apply Module.End.mem_eigenspace_iff.mpr
    change T.mulVec (A.mulVec v) = c • A.mulVec v
    rw [Matrix.mulVec_mulVec, ← (hT.2 A hA).eq, ← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul]
  refine ⟨c, Matrix.ext_iff_mulVec.mpr fun v => ?_⟩
  rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  exact Module.End.mem_eigenspace_iff.mp (show v ∈ f.eigenspace c from ht.ge Submodule.mem_top)

include hb in
/-- In particular any special subvariety containing this piece
is defined over the algebraic numbers. -/
theorem pathSpecial_defined_of_centralizer_rank
    (h : Filtered.rank F (G ⊓ C) ≤ Filtered.rank F (L ⊓ C))
    {Z : Subvariety B.X} (hZ : Z ∈ V.pathSpecial) (hle : Y ≤ Z) :
    Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) :=
  V.pathSpecial_defined_of_le hb hZ hle (V.domain_envelope_of_centralizer_rank hb y h)

end
end ZilberPink.Coordinates.Variation
