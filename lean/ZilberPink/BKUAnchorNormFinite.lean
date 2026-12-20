import ZilberPink.BKUAnchorNormTransport
import ZilberPink.ArcSheet
import ZilberPink.MTPullback
import ZilberPink.SPModelObj
import ZilberPink.TransportChart

/-!
# Finitely many pairs of squared norms at a common limit point

At the limit point the Weil form is positive definite. Hence in a
neighborhood only finitely many integral vectors have bounded
squared length. A pair of lengths preserved throughout a smooth
source must therefore be realized in the limiting fiber.
-/

namespace ZilberPink.Coordinates.Variation

open Set Matrix Filter Tensor
open scoped Topology ComplexOrder
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (x : B.X)

theorem continuousAt_anchorForm :
    ContinuousAt (fun t => weilForm V.weight V.label (V.Q x) (V.H x (B.M.value t))) (B.M.point x) := by
  refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
  unfold weilForm
  simp only [Matrix.mul_apply]
  exact tendsto_finsetSum _ fun k _ => (continuousAt_const.mul
    (V.continuousAt_torusOperator B.smooth (V.covers x) Complex.I k j)).tendsto

theorem continuousAt_anchorNorm (p : ℤ) (v : Vec r) :
    ContinuousAt (fun t => V.anchorNorm x (B.M.value t) p v) (B.M.point x) := by
  have hc : ContinuousAt (fun t => hodgeComponent V.label (V.H x (B.M.value t)) v p) (B.M.point x) := by
    simp only [FixedPart.component_eq]
    exact (V.continuousAt_marked_projection B.smooth x v p).sub
      (V.continuousAt_marked_projection B.smooth x v (p+1))
  have h : Continuous (fun t : Mat r × Vec r => MetricCompact.quadratic t.1 t.2) :=
    Complex.continuous_re.comp (continuous_snd.star.dotProduct (continuous_fst.matrix_mulVec continuous_snd))
  have hf := V.continuousAt_anchorForm x
  have hv : ContinuousAt (fun _ : B.M.Points => v) (B.M.point x) := continuousAt_const
  have h₁ := h.continuousAt.comp (hf.prodMk hv)
  have h₂ := h.continuousAt.comp (hf.prodMk (hv.sub hc))
  unfold anchorNorm AnchorNorm.pair
  exact h₁.prodMk h₂

/-- The list of possible limit vectors does not depend on the index,
source model, regular map, or choice of a lift. -/
theorem finite_anchorNorm (K : ℝ) :
    ∃ F : Finset (Vec r), (∀ v ∈ F, IntegralVec v) ∧
      ∀ (A : ModelObj) (f : A.X → B.X) (hf : A.M.RegularInCharts B.M f) (a : A.X) (p : ℤ) (v : Vec r),
        B.M.point x ∈ closure (range (B.M.point ∘ f)) → IntegralVec v → (V.pullback hf).FiniteMonodromyOrbit a v →
        (V.anchorNorm (f a) (f a) p v).1 ≤ K →
        ∃ u ∈ F, V.anchorNorm x x p u = V.anchorNorm (f a) (f a) p v := by
  classical
  have hc := V.continuousAt_anchorForm x
  obtain ⟨F,hi,hF⟩ := MetricCompact.finite_integral_near (S:=univ)
    (fun i j => (continuousAt_pi.mp (continuousAt_pi.mp hc i) j).continuousWithinAt)
    (weil_posDef (V.polarized x x (V.covers x))) K
  rw [nhdsWithin_univ] at hF
  refine ⟨F,hi,?_⟩
  intro A f hf a p v hx hv hmono hK
  let W := V.pullback hf
  let P := V.anchorNorm (f a) (f a) p v
  by_contra! hn
  have he : ∀ᶠ t in 𝓝 (B.M.point x), ∀ u ∈ F, V.anchorNorm x (B.M.value t) p u ≠ P :=
    (eventually_all_finset F).mpr fun u hu => (V.continuousAt_anchorNorm x p u).eventually_ne (hn u hu)
  have hm : ∀ᶠ t in 𝓝 (B.M.point x), B.M.value t ∈ V.patch x :=
    (B.M.eventually_point_iff _ _).mpr (V.openPatch _ _ (V.covers x))
  obtain ⟨_,⟨hb,hl,hd⟩,b,rfl⟩ := mem_closure_iff_nhds.mp hx _ (hm.and (hF.and he))
  change f b ∈ V.patch x at hb
  letI := A.M.pathConnected_points
  let γ := PathConnectedSpace.somePath (A.M.point a) (A.M.point b)
  let w := (W.transportChange γ).l.mulVec v
  let u := (V.transition hb (V.covers (f b))).l.mulVec w
  have hu : IntegralVec u :=
    (hv.mulVec (W.transportChange_integral γ).1).mulVec (V.transition_integral hb (V.covers (f b))).1
  have hu' : V.anchorNorm x (f b) p u = P :=
    (V.anchorNorm_transition hb (V.covers (f b)) p w).trans (W.anchorNorm_transport A.smooth hmono γ p)
  have hk : (V.anchorNorm x (f b) p u).1 ≤ K := by rw [hu'];exact hK
  exact hd u (hl u hu hk) hu'

end
end ZilberPink.Coordinates.Variation
