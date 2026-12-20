import ZilberPink.RemovableFamilyFrame
import ZilberPink.MTBlock

/-!
# Horizontal extension on a parameter space times a fiber
-/

namespace ZilberPink.Coordinates

open PuncturedLine Set Filter Function Matrix HodgeSum HorizontalExtension WeightEstimate Module
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {d k m : ℕ}

namespace LowerDimension

private theorem analytic_left (x : Vec (k+m)) : AnalyticAt ℂ (left (r:=k) (s:=m)) x :=
  analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp analyticAt_id (Fin.castAdd m i)

private theorem analytic_right (x : Vec (k+m)) : AnalyticAt ℂ (right (r:=k) (s:=m)) x :=
  analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp analyticAt_id (Fin.natAdd k i)

theorem Small.cylinder {S : Set (Vec k)} (hS : Small d S) (m : ℕ) :
    Small (d+m) (left (s:=m) ⁻¹' S) := by
  induction hS with
  | @image j U f hj hf =>
    let g : Vec (j+m) → Vec (k+m) := fun t => Fin.append (f (left t)) (right t)
    have hg : AnalyticOnNhd ℂ g (left ⁻¹' U) := by
      intro x hx
      apply analyticAt_pi_iff.mpr
      intro i
      induction i using Fin.addCases
      · simp only [Fin.append_left]
        exact analyticAt_pi_iff.mp ((hf _ hx).comp (analytic_left x)) _
      · simp only [Fin.append_right]
        exact analyticAt_pi_iff.mp (analytic_right x) _
    apply (Small.image (Nat.add_lt_add_right hj m) hg).subset
    rintro x ⟨z,hz,he⟩
    refine ⟨Fin.append z (right x),by simpa using hz,?_⟩
    exact ext_vec (by simpa [g] using he) (by simp [g])
  | subset _ he ih => exact ih.subset (preimage_mono he)
  | union _ ih => rw [preimage_iUnion];exact Small.union ih

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem Small.product_image {S : Set (Vec k)} (hS : Small d S)
    (e : (Vec k × E) ≃L[ℂ] Vec (k+finrank ℂ E)) :
    Small (d + finrank ℂ E) (e '' (S ×ˢ univ)) := by
  let L := (finBasis ℂ E).equivFun.toContinuousLinearEquiv
  let g := fun y : Vec (k+finrank ℂ E) => e (left y,L.symm (right y))
  have hg (y) : AnalyticAt ℂ g y := (e.analyticAt _).comp
    ((analytic_left y).prod ((L.symm.analyticAt _).comp (analytic_right y)))
  apply ((hS.cylinder _).project hg).subset
  rintro _ ⟨⟨u,v⟩,hu,rfl⟩
  exact ⟨Fin.append u (L v),by simpa using hu.1,by simp [g]⟩

end LowerDimension

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {S : Set (Vec k)} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem HorizontalExtension.markedSource_of_small_product (hS : LowerDimension.Small k S)
    {H : Vec k × E → Mat r} {x : Vec k × E}
    (h : ∀ᶠ y in 𝓝 x, y.1 ∉ S → MarkedSource w a Q H y)
    (hp : ∀ᶠ y in 𝓝 x, Polarized w a Q (H y))
    (hc : ∀ᶠ y in 𝓝 x, ContinuousAt (fun t => parts a (H t)) y) : MarkedSource w a Q H x := by
  have hd : finrank ℂ (Vec k × E) = finrank ℂ (Vec (k+finrank ℂ E)) := by simp
  let e := (LinearEquiv.ofFinrankEq _ _ hd).toContinuousLinearEquiv
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by simpa using e.symm.continuous.tendsto (e x)
  have hu : MarkedAt w a Q (H ∘ e.symm) (e x) := by
    apply markedAt_of_small (hS.product_image e) _ (ht.eventually hp)
    · exact (ht.eventually hc).mono fun y hy => hy.comp e.symm.continuous.continuousAt
    filter_upwards [ht.eventually h] with y hy hn
    have hh := hy (fun hv => hn ⟨e.symm y,⟨hv,mem_univ _⟩,e.apply_symm_apply y⟩)
    exact markedAt_iff.mpr (hh.comp (e.symm.analyticAt _))
  have hv := (markedAt_iff.mp hu).comp (e.analyticAt x)
  exact hv.of_eventuallyEq (Eventually.of_forall fun _ => by simp)

end
end ZilberPink.Coordinates
