import ZilberPink.SpectrumPullDominant
import ZilberPink.SpectrumPullPowers
import ZilberPink.SpectrumPullReturns
import ZilberPink.MultisectionIndex
import ZilberPink.BelyiCriterion

/-!
# Recovering algebraicity of the original spectrum from a dominant pullback

The image on fundamental groups has finite index. Powers of a
target loop lie in that image and their traces detect algebraicity
of the trace of the loop itself.
-/

namespace ZilberPink.ScottMotion

open Set Function Filter Matrix Coordinates PathCover Fuchsian Fuchsian.Infinitesimal
open BoundaryFamily ConjugateReturn AffineLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P Q : Finset ℂ} {A B : ℂ → Mat r} {g : ℂ → ℂ}

open Energy.Characters
variable (e : LineSubstitution P Q) (u : Space P)
    (ha : AnalyticOnNhd ℂ A (punctured Q)) (he : EqOn B (pull e.value A) (punctured P))

include he in
private theorem spectrum_on_image (g : (model P).Loops u) :
    (returnRep ha (planePoint (e.onModel u)) (L:=1) (by simp)
      (planeLoops (e.onModel u) (e.regular.loops u g))).trace ∈ spectrumAt P (planePoint u).val B := by
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (.mk γ) = g at hγ
  subst g
  let a : Path (planePoint u) (planePoint u) := γ.map (classicalLine P).symm.continuous
  let b : Path (planePoint (e.onModel u)) (planePoint (e.onModel u)) :=
    (e.regular.onPath γ).map (classicalLine Q).symm.continuous
  change (returnRep ha _ (L:=1) (by simp) (.fromPath (.mk b))).trace ∈ _
  refine ⟨planePoint u,a,rfl,?_⟩
  rw [returnRep_loop]
  exact congrArg trace (returnMatrix_pull a b e.analytic ha he (fun _ => rfl) 1)

include he ha in
theorem spectrum_algebraic_of_dominant_pull (hd : DenseRange e.onModel)
    (hs : ∀ t ∈ spectrumAt P (planePoint u).val B, IsAlgebraic ℚ t)
    (v : punctured Q) : ∀ t ∈ spectrumAt Q v.val A, IsAlgebraic ℚ t := by
  let H := (e.regular.loops u).range
  have hi : H.FiniteIndex := e.regular.finiteIndex_of_denseRange
    (A:=ThreePointOptima.base P) (B:=ThreePointOptima.base Q) hd ((model P).point u)
  let y := planePoint (e.onModel u)
  let ρ := (returnRep ha y (L:=1) (by simp)).comp (planeLoops (e.onModel u))
  rw [spectrumAt_change ha v y,spectrumAt_eq_range y ha (L:=1) (by simp)]
  rintro _ ⟨g,rfl⟩
  obtain ⟨k,rfl⟩ := (planeLoops_bijective (e.onModel u)).2 g
  change IsAlgebraic ℚ (ρ k).trace
  obtain ⟨m,hm,_,hk⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hi.index_ne_zero k
  apply AdjointMotion.algebraic_trace_of_power_moments hm
  intro i
  obtain ⟨a,ha'⟩ := H.pow_mem hk (i.val+1)
  rw [AdjointMotion.moments,←map_pow,←map_pow,←ha']
  exact hs _ (spectrum_on_image e u ha he a)

end
end ZilberPink.ScottMotion
