import ZilberPink.DirichletIterationBounds
import ZilberPink.DirichletWeightedData

/-!
# Bounds for the derivatives of a local energy density
-/

namespace ZilberPink.Energy.Dirichlet.Weighted.BoundedJets

open Function Matrix Filter Set Hermitian
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Frobenius
noncomputable section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {α : Type*} {x : E} {f g : α → E → F}

theorem congr (hf : BoundedJets f x) (he : ∀ i, g i =ᶠ[𝓝 x] f i) : BoundedJets g x := by
  refine ⟨fun i => ((eventually_eventually_nhds.mpr (he i)).and (hf.smooth i)).mono
    (fun _ hy => hy.2.congr_of_eventuallyEq hy.1),fun l => ?_⟩
  obtain ⟨K,hk,h⟩ := hf.bounded l
  exact ⟨K,hk,fun i => (parts_congr l (he i)).eq_of_nhds.symm ▸ h i⟩

theorem compact {f : E → F} {K : Set E} (hk : IsCompact K) (h : ∀ x ∈ K, Smooth f x) :
    BoundedJets (fun x : K => fun y => f (y+x.val)) 0 := by
  refine ⟨fun i => ?_,fun l => ?_⟩
  · have ht : Tendsto (fun y : E => y+i.val) (𝓝 0) (𝓝 i.val) := by
      simpa using (continuous_id.add continuous_const : Continuous (fun y : E => y+i.val)).tendsto 0
    exact (ht.eventually (h i i.2)).mono fun y hy => hy.comp y (contDiffAt_id.add contDiffAt_const)
  have hc : ContinuousOn (parts l f) K := fun y hy => (parts_smooth l (h y hy)).at.continuousAt.continuousWithinAt
  refine ⟨_,hk.image_of_continuousOn hc,fun y => ?_⟩
  simpa only [parts_translate,zero_add] using mem_image_of_mem (parts l f) y.2

theorem const (a : F) : BoundedJets (fun _ : α => fun _ : E => a) x :=
  ⟨fun _ => Smooth.const a,fun _ => ⟨_,isCompact_singleton,fun _ => mem_singleton _⟩⟩

theorem add (hf : BoundedJets f x) (hg : BoundedJets g x) : BoundedJets (fun i => f i + g i) x :=
  (hf.prod hg).map (contDiff_fst.add contDiff_snd)

theorem sub (hf : BoundedJets f x) (hg : BoundedJets g x) : BoundedJets (fun i => f i - g i) x :=
  (hf.prod hg).map (contDiff_fst.sub contDiff_snd)

theorem smul {a : α → E → ℝ} (ha : BoundedJets a x) (hf : BoundedJets f x) :
    BoundedJets (fun i y => a i y • f i y) x := (ha.prod hf).map (contDiff_fst.smul contDiff_snd)

theorem mul {A : Type} [NormedRing A] [NormedAlgebra ℝ A] {f g : α → E → A}
    (hf : BoundedJets f x) (hg : BoundedJets g x) : BoundedJets (fun i => f i * g i) x :=
  (hf.prod hg).map (contDiff_fst.mul contDiff_snd)

theorem bound (hf : BoundedJets f x) (l : List E) : ∃ C : ℝ, ∀ i, ‖parts l (f i) x‖ ≤ C := by
  obtain ⟨K,hk,h⟩ := hf.bounded l
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn continuous_id.continuousOn
  exact ⟨C,fun i => hC _ (h i)⟩

variable {r : ℕ} {H L : α → E → Mat r} {b : ℝ} {μ : α → E → ℂ}

theorem inverse (hf : BoundedJets H x) (hb : 0 < b) (h : ∀ i, Sector b (H i x)) :
    BoundedJets (fun i => (H i)⁻¹) x :=
  hf.comp (compact_sector hb) h (fun _ hA => smooth_inverse (F := id) (.of_forall fun _ => contDiffAt_id)
    (Sector.accretive hA hb).unit)

theorem speed (hf : BoundedJets H x) (hi : BoundedJets (fun i => (H i)⁻¹) x) (v : E × E) :
    BoundedJets (fun i => Dirichlet.speed (H i) v) x :=
  hi.mul ((hf.directional v.1).add ((hf.directional v.2).map (contDiff_id.const_smul Complex.I)))

theorem current (hf : BoundedJets H x) (hg : BoundedJets L x) :
    BoundedJets (fun i => Dirichlet.current (H i) (L i)) x :=
  (hf.mul hg).map (traceLinearMap (Fin r) ℝ ℂ).toContinuousLinearMap.contDiff

theorem density (hf : BoundedJets H x) (hi : BoundedJets (fun i => (H i)⁻¹) x)
    (hm : BoundedJets μ x) (hk : BoundedJets (fun i => (1-μ i * star (μ i))⁻¹) x) (v : E × E) :
    BoundedJets (fun i => Dirichlet.density (H i) (μ i) v) x := by
  have hu := hf.speed hi v
  have hw := hf.speed hi (bar v)
  have ha := hu.current hw
  have hc := hm.map Complex.conjCLE.toContinuousLinearMap.contDiff
  exact (((ha.sub (hm.mul (hu.current hu))).sub (hc.mul (hw.current hw))).add ((hm.mul hc).mul ha)).mul hk

end
end ZilberPink.Energy.Dirichlet.Weighted.BoundedJets
