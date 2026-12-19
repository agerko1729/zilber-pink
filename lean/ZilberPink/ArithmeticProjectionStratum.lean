import ZilberPink.AffinePrincipalImmersion
import ZilberPink.AALCoverProjection
import ZilberPink.SurjectiveDominating

/-!
# Dense arithmetic opens of the smallest arithmetic closed input
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {A : ModelObj} (hA : A.M.StableOverAlgebraics) (Y : Subvariety A.X)

def envelopeModel : Spread.OpenModel A hA (hA.envelope Y) where
  U := A.M.goodCoordinates (hA.envelope Y) (Order.height (hA.envelope Y)).toNat
  isOpen := A.M.isOpen_goodCoordinates _ _
  nonempty := A.M.exists_goodCoordinates _
  invariant σ _ h := ⟨hA.mapsTo_goodCoordinates (hA.mapsTo_envelope Y) _ σ h.1,hA.mapsTo_envelope Y σ h.2⟩
  good := inter_subset_left

namespace Spread.OpenModel

variable {hA Y}

def toSmoothPiece (T : OpenModel A hA Y) : SmoothPiece A Y where
  B := T.obj
  val := T.val
  regular := T.regular
  embedding := Topology.IsEmbedding.subtypeVal
  U := T.U
  isOpen := T.isOpen
  range_val := Subtype.range_val

end Spread.OpenModel

/-- Every relatively open invariant piece of the envelope meets the
original input, even if the input is not defined over the algebraics. -/
theorem meets_envelope_piece (P : SmoothPiece A (hA.envelope Y))
    (hi : ∀ σ, MapsTo (hA.act σ) (range P.val) (range P.val)) :
    ((Y : Set A.X) ∩ range P.val).Nonempty := by
  let D := (hA.envelope Y : Set A.X) ∩ (range P.val)ᶜ
  have he : D = (hA.envelope Y : Set A.X) ∩ P.Uᶜ := by
    unfold D
    rw [P.range_val]
    ext x
    simp only [mem_inter_iff,mem_compl_iff]
    tauto
  have hd : Chow.DefinedOverAlgebraics A.M.chow D := hA.defined_of_mapsTo (he.symm ▸ (hA.envelope Y).isClosed.inter P.isOpen.isClosed_compl)
    (fun σ _ h => ⟨hA.mapsTo_envelope Y σ h.1,hA.mapsTo_compl hi σ h.2⟩)
  by_contra hn
  have hY : (Y : Set A.X) ⊆ D := fun x hx => ⟨hA.le_envelope Y hx,fun hr => hn ⟨x,hx,hr⟩⟩
  have hh : (hA.envelope Y : Set A.X) ⊆ D := A.M.arithmeticClosure_minimal hd hY
  obtain ⟨x,hx⟩ := P.nonempty
  exact (hh hx.2).2 (P.range_val.symm ▸ hx)
end
end ZilberPink.Coordinates
