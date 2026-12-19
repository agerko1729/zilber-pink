import ZilberPink.DivisorGeometryTransverse

/-!
# A single smooth boundary divisor

In contrast to CoordinateBoundary, the chart test requires equality
with the preimage of the omitted divisor. Its transverse version
uses the same straightening as coordinateBoundary_iff_transverse.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {U : Set X}

def SingleBoundary (M : ProjectiveModel X n) (U : Set X) : Prop :=
  ∀ x ∉ U, ∃ (d : ℕ) (A : M.LocalPlot univ x d) (i : Fin d), ∀ᶠ t in 𝓝 0, A.g t ∈ U ↔ t i ≠ 0

theorem SingleBoundary.coordinate (h : M.SingleBoundary U) : M.CoordinateBoundary U := by
  intro x hx
  obtain ⟨d,A,i,hA⟩ := h x hx
  exact ⟨d,A,hA.mono fun _ ht hu => ht.mpr (hu i)⟩

theorem SingleBoundary.of_transverse
    (h : ∀ x ∉ U, ∃ (d : ℕ) (A : M.LocalPlot univ x d) (f : Vec d → Vec 1),
      AnalyticAt ℂ f 0 ∧ f 0 = 0 ∧ Function.Surjective (fderiv ℂ f 0) ∧
      ∀ᶠ t in 𝓝 0, A.g t ∈ U ↔ f t 0 ≠ 0) : M.SingleBoundary U := by
  intro x hx
  obtain ⟨d,A,f,ha,h₀,hd,he⟩ := h x hx
  obtain ⟨p,q,hp,hq,hp₀,hq₀,hf,hinv⟩ := PuncturedCube.straighten ha h₀ hd
  have ht : Tendsto p (𝓝 0) (𝓝 0) := by simpa only [hp₀] using hp.continuousAt.tendsto
  have hg : M.Plot (A.g ∘ p) := Plot.comp_at (by simpa only [hp₀,zero_add] using A.plot) hp
  have hc := A.germAnalytic_parameters.continuousAt
  have ht' : Tendsto (A.q ∘ M.chart A.j ∘ M.value) (𝓝 (M.point x)) (𝓝 0) := by
    simpa only [Function.comp_apply,M.value_point,A.origin] using hc.tendsto
  have hi := (M.eventually_point_iff x _).mp (ht'.eventually hinv)
  let B : M.LocalPlot univ x (1+d) :=
    { j := A.j
      g := A.g ∘ p
      q := q ∘ A.q
      plot := hg
      center := by rw [Function.comp_apply,hp₀,A.center]
      lands := .of_forall fun _ => mem_univ _
      analytic := hq.comp_of_eq A.analytic A.origin
      origin := by rw [Function.comp_apply,A.origin,hq₀]
      recovers := (A.recovers.and hi).mono fun y h hy => by
        obtain ⟨hj,hrec⟩ := h.1 hy
        exact ⟨hj,(congrArg A.g h.2).trans hrec⟩ }
  refine ⟨_,B,Fin.castAdd d 0,?_⟩
  filter_upwards [ht.eventually he,hf] with t ht hf
  rw [hf] at ht
  exact ht

end ZilberPink.Coordinates.ProjectiveModel
