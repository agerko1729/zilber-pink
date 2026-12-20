import ZilberPink.MotionNormalizedEquation
import ZilberPink.MotionSpectrumWord

/-!
# Ordinary returns under affine changes of coordinate
-/

namespace ZilberPink.ScottMotion

open Set Function Filter Matrix Coordinates PathCover Fuchsian Fuchsian.Infinitesimal
open Equations Equations.Filtered PlaneVariation ConjugateReturn AffineLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {Q P : Finset ℂ} {x y : punctured P}
    {V : Variation (model P) r} {A B : ℂ → Mat r}

open Energy.Characters LogDegree

namespace AffineSites

open scoped unitInterval
variable (e : AffineSites Q P) {u : punctured Q} {γ : Path u u} {δ : Path x x}

private theorem along {f : I → Mat r} (h : Along (LinearAt A) δ f)
    (he : ∀ t, e.coord (γ t).val = (δ t).val) : Along (LinearAt (e.pull A)) γ f := by
  intro s
  obtain ⟨U,hU,hu⟩ := h s
  refine ⟨U ∘ e.coord,?_,?_⟩
  · rw [← he s] at hU
    exact ((e.coord_deriv _).continuousAt.eventually hU).mono (fun t ht => e.pull_eq U t ht)
  filter_upwards [hu] with t ht
  change f t = U (e.coord (γ t).val)
  rw [he,ht]

theorem returns (he : ∀ t, e.coord (γ t).val = (δ t).val) (N : Mat r) :
    returnMatrix (e.pull A) γ N = returnMatrix A δ N := by
  have h : Along (LinearAt (e.pull A)) γ = Along (LinearAt A) δ := by
    funext f
    apply propext
    refine ⟨fun hh => ?_,fun hh => e.along hh he⟩
    have hj := e.symm.along hh (γ:=δ) (fun t => by rw [←he,e.left])
    rwa [e.pull_inverse] at hj
  unfold returnMatrix
  rw [h]

private theorem spectrum_subset (w : ℂ) :
    spectrumAt Q w (e.pull A) ⊆ spectrumAt P (e.coord w) A := by
  rintro t ⟨v,γ,hv,hγ⟩
  refine ⟨e.point v,(e.change v).onPath γ,congrArg e.coord hv,?_⟩
  rw [←e.returns (γ:=γ) (fun _ => rfl),hγ]

theorem spectrum (w : ℂ) (A : ℂ → Mat r) :
    spectrumAt Q w (e.pull A) = spectrumAt P (e.coord w) A := by
  refine Subset.antisymm (e.spectrum_subset w) ?_
  have h := e.symm.spectrum_subset (A:=e.pull A) (e.coord w)
  rwa [e.pull_inverse,e.left] at h

end AffineSites
end
end ZilberPink.ScottMotion
