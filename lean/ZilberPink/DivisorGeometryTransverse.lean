import ZilberPink.DivisorGeometryStraighten

/-!
# Testing a divisor boundary by independent local equations

On each local plot it is enough that the omitted points
lie in the union of the zero sets of a holomorphic tuple
with independent differentials at the center.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n) (U : Set X)

theorem coordinateBoundary_iff_transverse :
    M.CoordinateBoundary U ↔ ∀ x ∉ U, ∃ (d k : ℕ) (A : M.LocalPlot univ x d) (f : Vec d → Vec k),
      AnalyticAt ℂ f 0 ∧ f 0 = 0 ∧ Function.Surjective (fderiv ℂ f 0) ∧
      ∀ᶠ t in 𝓝 0, (∀ i, f t i ≠ 0) → A.g t ∈ U := by
  constructor
  · intro h x hx
    obtain ⟨d,A,hA⟩ := h x hx
    refine ⟨d,d,A,id,analyticAt_id,rfl,?_,hA⟩
    rw [fderiv_id]
    exact Function.surjective_id
  intro h x hx
  obtain ⟨d,k,A,f,ha,h₀,hd,he⟩ := h x hx
  obtain ⟨p,q,hp,hq,hp₀,hq₀,hf,hinv⟩ := PuncturedCube.straighten ha h₀ hd
  have ht : Tendsto p (𝓝 0) (𝓝 0) := by simpa only [hp₀] using hp.continuousAt.tendsto
  have hg : M.Plot (A.g ∘ p) := Plot.comp_at (by simpa only [hp₀,zero_add] using A.plot) hp
  have hc := A.germAnalytic_parameters.continuousAt
  have ht' : Tendsto (A.q ∘ M.chart A.j ∘ M.value) (𝓝 (M.point x)) (𝓝 0) := by
    simpa only [Function.comp_apply,M.value_point,A.origin] using hc.tendsto
  have hi := (M.eventually_point_iff x _).mp (ht'.eventually hinv)
  let B : M.LocalPlot univ x (k+d) :=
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
  refine ⟨_,B,?_⟩
  filter_upwards [ht.eventually he,hf] with t ht hf hne
  apply ht
  rw [hf]
  exact fun i => hne (Fin.castAdd d i)

end ZilberPink.Coordinates.ProjectiveModel
