import ZilberPink.PlaneVariationTensor
import ZilberPink.PlaneVariationGrowth

/-! The coefficients of a bilinear operation preserved by parallel transport. -/

namespace ZilberPink.Coordinates.PlaneVariation

open Matrix Filter Metric HodgeMinors Energy.Hermitian.EndCover
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {f : ℂ → X} {P : Finset ℂ} {V : Variation M d} {hf : Curve M P f}

def Operation.Flat (J : Operation d) (V : Variation M d) : Prop :=
  ∀ {x y} (γ : Path (M.point x) (M.point y)), J.Invariant (V.transportChange γ)

private theorem reached (hf : Curve M P f) {z : ℂ} (hz : z ∉ P) :
    ∀ᶠ t in 𝓝 z, ∃ γ : Path (M.point (f z)) (M.point (f t)),
      (V.transportChange γ).l = V.nativeBasis f (f z) t := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp ((V.nativeChart_open hf (f z)).mem_nhds ⟨hz,V.covers _⟩)
  have hc : ContinuousOn (M.point ∘ f) (ball z r) := fun u hu => (hf u (h hu).1).continuousAt.continuousWithinAt
  have h₀ : z ∈ ball z r := mem_ball_self hr
  filter_upwards [ball_mem_nhds z hr] with t ht
  obtain ⟨γ,hγ⟩ := (((convex_ball z r).isPathConnected ⟨z,h₀⟩).joinedIn z h₀ t ht).map_continuousOn hc
  change Path (M.point (f z)) (M.point (f t)) at γ
  have hs : ∀ s, M.value (γ s) ∈ V.patch (f z) := by
    intro s
    obtain ⟨u,hu,he⟩ := hγ s
    exact (congrArg (fun y => M.value y ∈ V.patch (f z)) he).mp (h hu).2
  have he := V.transportChange_in γ hs (V.covers _) (h ht).2
  change V.transportChange γ = V.transition (V.covers _) (h ht).2 * V.transition (V.covers _) (V.covers _) at he
  rw [V.transition_self,mul_one] at he
  refine ⟨γ,?_⟩
  rw [he]
  exact (Matrix.inv_eq_right_inv (V.transition (h ht).2 (V.covers _)).lv).symm

namespace Global

variable (F : Global V hf) (J : Operation d) (v : Vec d)

def transformed (z : ℂ) := J.transform (F.F z)⁻¹ v

theorem analytic_transformed (hJ : J.Flat V) {z : ℂ} (hz : z ∉ P) :
    AnalyticAt ℂ (F.transformed J v) z := by
  have hi : z ∈ V.nativeChart P f (f z) := ⟨hz,V.covers _⟩
  have ha : AnalyticAt ℂ (fun t => (F.C (f z) t)⁻¹) z := by
    apply (frobenius_analytic (F.gauge_analytic (i := .inl (f z)) hi)).congr
    filter_upwards [(V.nativeChart_open hf (f z)).eventually_mem hi] with t ht
    rw [show F.C (f z) t = _ from (F.gauge_inv (i := .inl (f z)) ht).symm,
      nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (F.gauge_det (i := .inl (f z)) ht))]
  apply (J.analytic_transform v (frobenius_analytic (F.C_analytic hi)) ha).congr
  filter_upwards [reached (V := V) hf hz] with t ht
  obtain ⟨γ,hγ⟩ := ht
  rw [C,← hγ,J.transform_mul (hJ γ)]
  rfl

theorem transformed_end (hJ : J.Flat V) (q : Pole P) {z : ℂ} (hz : z ∈ q.region) (hn : z ∉ P) :
    F.transformed J v z =
      J.transform (F.reverse (.inr q) z * phase (V.endBasis hf q).G.D.L (logCoord (q.param z))) v := by
  let E := V.endBasis hf q
  let G := E.G
  let t := q.param z
  let u := logParameter G.k 1 (Complex.log t)
  have hu : u ∈ upper := logParameter_mem G.bounds.ramified.pos 1
    (by rw [Complex.exp_log (q.param_ne hz hn)];exact (q.param_lt hz).le)
  obtain ⟨γ,hγ⟩ := (G.flat u hu).1
  have he : (F.F z)⁻¹ = F.reverse (.inr q) z * phase G.D.L (logCoord t) * (V.transportChange γ).l := by
    rw [hγ,mul_assoc]
    change _ = (F.F z)⁻¹ * (G.toLog t)⁻¹ * G.toLog t
    rw [mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (G.toLog_det t)),mul_one]
  rw [transformed,he,J.transform_mul (hJ γ)]

end Global
end
end ZilberPink.Coordinates.PlaneVariation
