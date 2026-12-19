import ZilberPink.RelativeMaximalPull
import ZilberPink.MaximalChartPoints
import ZilberPink.AffinePrincipalImmersion

/-!
# Lower-dimensional slices of a single system
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {A : ModelObj} {r : ℕ} (V : Variation A.M r)

def RelativePointTest : Prop :=
  ∀ Y, V.data.p Y = sdim Y → ¬ (Y : Set A.X) ⊆ closure (V.maximalDropsIn Y)

def OrbitOnSmaller (n : ℕ) : Prop :=
  ∀ (B : ModelObj) (f : B.X → A.X) (hf : B.M.RegularInCharts A.M f), Injective f →
    sdim (whole B.X) < n → (V.pullback hf).data.p (whole B.X) = sdim (whole B.X) →
    (V.pullback hf).OpenOrbitBound

variable {V} {B : ModelObj} {f : B.X → A.X} (hf : B.M.RegularInCharts A.M f) (hi : Injective f)

include hi in
theorem RelativePointTest.nondense (h : V.RelativePointTest)
    (he : (V.pullback hf).data.p (whole B.X) = sdim (whole B.X)) :
    ¬ Dense (V.pullback hf).maximalPointDrops := by
  rw [V.pullback_period hf A.smooth,← hf.sdim_imageClosure_eq_of_injOn _ hi.injOn] at he
  exact fun hd => h _ he (V.maximalDrops_image_dense hf hi hd)

include hi in
theorem OrbitOnSmaller.slices {n : ℕ} (h : V.OrbitOnSmaller n) (hd : sdim (whole B.X) ≤ n) :
    (V.pullback hf).LowerSliceBound := by
  let W := V.pullback hf
  intro C hl hc
  obtain ⟨P⟩ := B.exists_smoothPiece C
  have ht : P.regular.imageClosure (whole P.B.X) = C := by
    apply SetLike.coe_injective
    change closure (P.val '' univ) = _
    rw [image_univ,P.closure_range]
  have hm : sdim (whole P.B.X) = sdim C := by
    rw [← P.regular.sdim_imageClosure_eq_of_injOn _ P.embedding.injective.injOn,ht]
  have hP : (W.pullback P.regular).data.p (whole P.B.X) = sdim (whole P.B.X) := by
    rw [W.pullback_period P.regular B.smooth,ht,hm,hc]
  have hh : (W.pullback P.regular).OpenOrbitBound :=
    h P.B _ (hf.comp P.regular) (hi.comp P.embedding.injective) (by omega) hP
  exact P.source_drops_of_nondense W (hh.nondense hP)

end Variation
end
end ZilberPink.Coordinates
