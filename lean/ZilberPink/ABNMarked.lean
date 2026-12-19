import ZilberPink.ABNTransport
import ZilberPink.ZOGermGroup

/-!
# Marked generic heights at affine patch samples
-/

namespace ZilberPink.Coordinates.Variation

open Tensor Set
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) (i : X)

include hs in
theorem polynomial_marked_height :
    ∃ C N : ℕ, ∀ (y : X) (U : ℝ), y ∈ V.patch i → 1 ≤ U →
      (∀ j, (weilForm V.weight V.label (V.Q i) (V.H i y) j j).re ≤ U) →
      ∀ (Z : Subvariety X) (v : X), v ∈ (Z : Set X) → v ∈ V.patch i → V.dimPointLie v = V.data.g Z →
      V.markedGroup i y ⊆ V.markedGroup i v →
        let b := pointBasisHeight V.weight V.label (V.H i v)
        (b : ℝ) ≤ C * U^N * V.intrinsicHeight Z ∧ V.intrinsicHeight Z ≤ C * b := by
  obtain ⟨C,N,h⟩ := V.polynomial_intrinsicHeight_real hs i
  refine ⟨C,N,fun y U hy hU hW Z v hv hi hm hg => ?_⟩
  let e := V.transition hi (V.covers v)
  have he : e.act '' V.markedGroup v v = V.markedGroup i v := e.pointGroup_eq (V.compatibility i v v hi (V.covers v))
  have hp := V.isometry i v v hi (V.covers v)
  have hB := (V.polarized v v (V.covers v)).of_rational_isometry (V.polarized i v hi) e hp
  have he' : pointGroup V.weight V.label (e.l * V.H v v) = V.markedGroup i v :=
    (e.pointGroup_eq (fun _ => (columnSpace_mul _ _ _).symm)).symm.trans he
  have hb : pointBasisHeight V.weight V.label (e.l * V.H v v) = pointBasisHeight V.weight V.label (V.H i v) :=
    basisHeight_eq_of_pointGroup_eq hB (V.polarized i v hi) he' _ _
  rw [← hb]
  exact h _ U (V.polarized i y hy) hU hW Z v hv hm e (V.transition_integral hi (V.covers v)) hp (hg.trans he.ge)

include hs in
theorem polynomial_germ_height :
    ∃ C N : ℕ, ∀ (y : X) (U : ℝ), y ∈ V.patch i → 1 ≤ U →
      (∀ j, (weilForm V.weight V.label (V.Q i) (V.H i y) j j).re ≤ U) →
      ∀ (Z : Subvariety X) (d : ℕ), Nonempty (M.LocalPlot (Z : Set X) y d) →
        ∃ v ∈ (Z : Set X), v ∈ V.patch i ∧ V.dimPointLie v = V.data.g Z ∧
          V.germGroup Z i y = V.markedGroup i v ∧
          let b := pointBasisHeight V.weight V.label (V.H i v)
          (b : ℝ) ≤ C * U^N * V.intrinsicHeight Z ∧ V.intrinsicHeight Z ≤ C * b := by
  obtain ⟨C,N,h⟩ := V.polynomial_marked_height hs i
  refine ⟨C,N,fun y U hy hU hW Z d ⟨P⟩ => ?_⟩
  obtain ⟨v,hv,hi,hG,hg,hm,_⟩ := V.germGroup_maximal hs P hy
  exact ⟨v,hv,hi,hm,hG,h y U hy hU hW Z v hv hi hm (hg.self (P.center ▸ P.lands.self_of_nhds)).2⟩

end
end ZilberPink.Coordinates.Variation
