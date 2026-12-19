import ZilberPink.MaximalSlicePoints
import ZilberPink.EmbeddedSystem
import ZilberPink.PointZilberPink

/-!
# The induction hypothesis in the dimension of the base
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

/-- Only generically immersive systems are needed on smaller bases. -/
def SmallerOrbitTests (n : ℕ) : Prop :=
  ∀ (B : ModelObj) (r : ℕ) (V : Variation B.M r), sdim (whole B.X) < n →
    V.data.p (whole B.X) = sdim (whole B.X) → V.OpenOrbitBound

theorem SmallerOrbitTests.slices {n : ℕ} (h : SmallerOrbitTests n) {A : ModelObj} {r : ℕ}
    (W : Variation A.M r) (hd : sdim (whole A.X) ≤ n) : W.LowerSliceBound := by
  intro C hl hc
  obtain ⟨P⟩ := A.exists_smoothPiece C
  have ht : P.regular.imageClosure (whole P.B.X) = C := by
    apply SetLike.coe_injective
    change closure (P.val '' univ) = _
    rw [image_univ,P.closure_range]
  have hm : sdim (whole P.B.X) = sdim C := by
    rw [← P.regular.sdim_imageClosure_eq_of_injOn _ P.embedding.injective.injOn,ht]
  have hP : (W.pullback P.regular).data.p (whole P.B.X) = sdim (whole P.B.X) := by
    rw [W.pullback_period P.regular A.smooth,ht,hm,hc]
  have hh := h P.B _ (W.pullback P.regular) (by omega) hP
  exact P.source_drops_of_nondense W (hh.nondense hP)

namespace EmbeddedSystem

variable (E : EmbeddedSystem)

def above (H : ℕ) : Set E.B.X := {x ∈ E.maximalPoints | H < E.V.intrinsicHeight (point x)}

theorem dense_above {n : ℕ} (h : SmallerOrbitTests n) (he : E.d ≤ n)
    (hb : ¬ E.V.OpenPointBound) (H : ℕ) : Dense (E.above H) := by
  rw [above,E.maximalPoints_eq]
  apply E.V.dense_maximalPointDrops (AffinePrincipal.sliceCoord E.p E.hp)
    (AffinePrincipal.sliceCoord_regular _ _) (AffinePrincipal.sliceCoord_separates _ _) (E.period _) _ hb
  exact h.slices _ (by rw [AffinePrincipal.dimension]; omega)

end EmbeddedSystem
end
end ZilberPink.Coordinates
