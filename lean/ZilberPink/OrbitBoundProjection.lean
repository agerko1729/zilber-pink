import ZilberPink.PeriodOpenDrop
import ZilberPink.NumericalNonDensity
import ZilberPink.EACover
import ZilberPink.GOTransport

/-!
# Transferring the generic codimension bound across finite projections and dense opens
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {A B : ModelObj} {r : ℕ} {V : Variation A.M r}

theorem OpenOrbitBound.pullback_finite (h : V.OpenOrbitBound) {f : B.X → A.X}
    (hf : B.M.RegularInCharts A.M f) (ho : Surjective f) (hh : ∀ x, (f ⁻¹' {x}).Finite) :
    (V.pullback hf).OpenOrbitBound := by
  obtain ⟨U,hu,⟨x,hx⟩,hb⟩ := h
  obtain ⟨y,rfl⟩ := ho x
  refine ⟨f ⁻¹' U,hu.preimage hf.continuous,⟨y,hx⟩,?_⟩
  rintro Y ⟨z,hz,hz'⟩
  have he := hf.imageClosure_whole ho.denseRange
  have hd := hf.sdim_imageClosure_of_finite_fibers hh
  have ht := hb (hf.imageClosure Y) ⟨f z,subset_closure ⟨z,hz,rfl⟩,hz'⟩
  rw [← he,hd,hd] at ht
  rw [(V.pullback_ranks hf A.smooth _).2,(V.pullback_ranks hf A.smooth _).2]
  exact ht

theorem openOrbitBound_of_piece (P : SmoothPiece A (whole A.X))
    (h : closure (locus (V.pullback P.regular).data.numerical) ≠ univ) : V.OpenOrbitBound := by
  obtain ⟨D,hd,hp,ht⟩ := P.source_drops_of_nondense V h
  obtain ⟨x,_,hx⟩ := not_subset.mp hp.not_ge
  refine ⟨Dᶜ,hd.isOpen_compl,⟨x,hx⟩,?_⟩
  rintro Y ⟨y,hy,hn⟩
  by_contra! he
  apply hn
  refine ht Y (le_whole Y) ?_ hy
  change V.data.a Y - sdim Y < V.data.a (whole A.X) - sdim (whole A.X)
  omega

theorem openOrbitBound_small_or_full
    (h : r ≤ 3 ∨ V.data.p (whole A.X) = 0 ∨ V.data.a (whole A.X) ≤ 1 ∨
      V.data.p (whole A.X) = V.data.a (whole A.X)) : V.OpenOrbitBound := by
  obtain ⟨z⟩ := (inferInstance : Nonempty A.X)
  obtain ⟨Γ,hΓ,hl⟩ := V.exists_arithmeticLevel A.smooth z
  have hh := V.zilberPink_small_or_full A.smooth hΓ hl h
  rw [V.atypicalByDimension_eq A.smooth hΓ hl.domain] at hh
  exact openOrbitBound_of_numerical_nondense A.smooth (V.nondense_of_combined hΓ hl.domain hh)

end Variation
end
end ZilberPink.Coordinates
