import ZilberPink.TraceEvidenceLift
import ZilberPink.TraceEvidenceAverage
import ZilberPink.TraceEvidencePullback
import ZilberPink.TraceEvidenceCriterion

/-!
# Arithmetic flat realizations on covering curves imply the ordinary trace test

The cover, the map into the chart and the inclusion of the summand
are complex algebraic. Only the ambient form is arithmetic.
-/

namespace ZilberPink.Fuchsian.Infinitesimal.TraceEvidence

open Filter Function Set Metric PathCover Coordinates DiskFlow Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {r : ℕ} {P : Finset ℂ} {A B F U : ℂ → Mat r}

open PlaneVariation ScottMotion LogDegree
variable {X : Type} [TopologicalSpace X] {n d s : ℕ} {M : ProjectiveModel X n}
  {G : M.CurveProjection P} {D : Form d s}

/-- A horizontal direct summand of a pullback on a covering curve.
Derivatives are in the local coordinate given by the projection. -/
structure Summand (G : M.CurveProjection P) (D : Form d s) (A : ℂ → Mat r) where
  v : X → Data d r s
  regular_z : ∀ j, Scalar M (fun x => (v x).z j)
  regular_K : ∀ i j, Scalar M (fun x => (v x).K i j)
  horizontal : ∀ (f : ℂ → X) t, SectionAt G f t → Data.Restricts D A (v ∘ f) t

namespace Summand

variable [IrreducibleSpace X] (H : Summand G D A) {x : punctured P}
    {V : Variation (AffineLine.model P) r} {e : Fin r → ℤ}

theorem solves (ha : AnalyticOnNhd ℂ A (punctured P)) (δ : ArithmeticDerivation)
    {f : ℂ → X} {t : ℂ} (hs : ∀ᶠ z in 𝓝 t, SectionAt G f z) :
    SolvesAt A (arithVel δ A) (fun u => Data.value D δ A u (H.v (f u))) t := by
  have ht := hs.self_of_nhds
  have hn : t ∉ P := ht.2.self_of_nhds ▸ AffineLine.coord_notMem (G.f (f t))
  exact Data.solves δ (ha t hn).differentiableAt (hs.mono fun z hz => H.horizontal f z hz)
    (fun j => (H.regular_z j).algebraicGerm G ht)
    (fun i j => (H.regular_K i j).algebraicGerm G ht)

include H

theorem solution (ha : AnalyticOnNhd ℂ A (punctured P)) (δ : ArithmeticDerivation) :
    ∃ F, Solution P A (arithVel δ A) F := by
  let j := AffineLine.classicalLine P
  let p := j.symm ∘ G.regular.onPoints
  have hc : IsCoveringMap p := G.cover.homeomorph_comp _
  let t := defaultMark P
  have he : p ⁻¹' {t} = G.regular.onPoints ⁻¹' {j t} := by
    ext u
    exact j.symm_apply_eq
  have hf : (p ⁻¹' {t}).Finite := he.symm ▸ G.finite (j t)
  have hn : (p ⁻¹' {t}).Nonempty := (j.symm.surjective.comp G.onto) t
  apply descent hc t hf hn (fun z u => Data.value D δ A z (H.v (M.value u)))
  intro z f h
  apply H.solves ha δ (f:=M.value ∘ f)
  filter_upwards [h,eventually_eventually_nhds.mpr h] with u hu hv
  exact ⟨hu.1,hv.mono fun _ hh => hh.2⟩

theorem passes (N : Net P A x) (ha : AnalyticOnNhd ℂ A (punctured P)) : N.Passes := by
  intro δ
  obtain ⟨F,h⟩ := H.solution ha δ
  exact N.smallErrors_of_solution h

theorem integral (R : Realization V A) (hA : NormalSplit P A e) : IntegralSpectra P A := by
  have ha : AnalyticOnNhd ℂ A (punctured P) := fun _ ht => R.analytic_connection ht
  obtain ⟨N⟩ := exists_net ha (defaultMark P)
  exact (N.passes_iff_integral R hA).mp (H.passes N ha)

end Summand
end
end ZilberPink.Fuchsian.Infinitesimal.TraceEvidence
