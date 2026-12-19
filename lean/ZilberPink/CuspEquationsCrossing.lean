import ZilberPink.DivisorGeometryTransverse
import ZilberPink.WallPlotBoundary

/-!
# An exact local normal-crossings boundary

The divisor is the whole omitted set in these charts.
The straightening argument follows `DivisorGeometryTransverse`.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {U : Set X}

def ExactCrossing (M : ProjectiveModel X n) (U : Set X) : Prop :=
  ∀ x ∉ U, ∃ (k d : ℕ) (A : M.LocalPlot univ x (k+d)), 0 < k ∧
    ∀ᶠ t in 𝓝 0, A.g t ∈ U ↔ ∀ i : Fin k, t (Fin.castAdd d i) ≠ 0

theorem ExactCrossing.coordinate (h : M.ExactCrossing U) : M.CoordinateBoundary U := by
  intro x hx
  obtain ⟨k,d,A,_,hA⟩ := h x hx
  exact ⟨_,A,hA.mono fun t ht h => ht.mpr (fun i => h (Fin.castAdd d i))⟩

theorem ExactCrossing.of_transverse
    (h : ∀ x ∉ U, ∃ (d k : ℕ) (A : M.LocalPlot univ x d) (f : Vec d → Vec k),
      AnalyticAt ℂ f 0 ∧ f 0 = 0 ∧ Function.Surjective (fderiv ℂ f 0) ∧
      ∀ᶠ t in 𝓝 0, A.g t ∈ U ↔ ∀ i, f t i ≠ 0) : M.ExactCrossing U := by
  intro x hx
  obtain ⟨d,k,A,f,ha,h₀,hd,he⟩ := h x hx
  have hk : 0 < k := by
    by_contra! hn
    have hb : k = 0 := Nat.eq_zero_of_le_zero hn
    subst k
    exact hx (A.center ▸ he.self_of_nhds.mpr (fun i => Fin.elim0 i))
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
  refine ⟨k,d,B,hk,?_⟩
  filter_upwards [ht.eventually he,hf] with t ht hf
  change A.g (p t) ∈ U ↔ _
  rw [ht,hf]
  rfl

end ZilberPink.Coordinates.ProjectiveModel
