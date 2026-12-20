import ZilberPink.MotionSpectrumWord

/-!
# Continuation of a countable scalar spectrum through analytic charts
-/

namespace ZilberPink.ScottMotion

open Set Function Filter Matrix Coordinates PathCover Fuchsian Fuchsian.Infinitesimal
open Equations Equations.Filtered PlaneVariation ConjugateReturn AffineLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r l n : ℕ} {P D : Finset ℂ} {x : punctured P} {y : punctured D} {w : ℂ}
    {A : ℂ → Mat r} {L : Mat r} {S : Set (Path x x)}

open Metric
variable {X I : Type} [TopologicalSpace X] {s : X} {H : X → Set ℂ} {K : Set ℂ}
    {a : Vec n} {F : Vec n → X} {b : I → Vec n → ℂ}

private theorem scalar_identity {U : Set (Vec n)} (hU : IsPreconnected U) (hs : a ∈ U)
    {f : Vec n → ℂ} (hf : AnalyticOnNhd ℂ f U) (hK : K.Countable)
    (h : ∀ᶠ t in 𝓝 a, f t ∈ K) : ∀ t ∈ U, f t = f a := by
  obtain ⟨R,hR,hh⟩ := Metric.mem_nhds_iff.mp ((hf _ hs).eventually_analyticAt.and h)
  have ht : f '' ball a R ⊆ K := by rintro _ ⟨_,hu,rfl⟩;exact (hh hu).2
  have he : (f '' ball a R).Subsingleton :=
    hK.isTotallyDisconnected _ ht ((isConnected_ball hR).isPreconnected.image f
      (fun _ hu => (hh hu).1.continuousAt.continuousWithinAt))
  have hz : f =ᶠ[𝓝 a] fun _ => f a :=
    mem_of_superset (ball_mem_nhds a hR) fun _ hu => he (mem_image_of_mem _ hu) (mem_image_of_mem _ (mem_ball_self hR))
  exact fun _ hu => hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hU hs hz hu

/-- The index type can be infinite. A common chart for the full
spectrum is essential. -/
theorem spectrum_from_interior (hK : K.Countable) (hs : s ∈ closure (interior {x | H x = K}))
    (ha : ∀ U ∈ 𝓝 a, F '' U ∈ 𝓝 s)
    (ht : ∀ᶠ t in 𝓝 a, ContinuousAt F t ∧ H (F t) = range (fun i => b i t) ∧ ∀ i, AnalyticAt ℂ (b i) t) :
    s ∈ interior {x | H x = K} := by
  obtain ⟨R,hR,hh⟩ := Metric.mem_nhds_iff.mp ht
  have hN := ha _ (ball_mem_nhds a hR)
  obtain ⟨_,⟨z,hz,rfl⟩,he⟩ := mem_closure_iff_nhds.mp hs _ hN
  have hc (i) : ∀ t ∈ ball a R, b i t = b i z := by
    apply scalar_identity (isConnected_ball hR).isPreconnected hz (fun t ht => (hh ht).2.2 i) hK
    filter_upwards [isOpen_ball.mem_nhds hz,(hh hz).1.eventually (mem_interior_iff_mem_nhds.mp he)] with t ht hu
    rw [← show H (F t) = K from hu,(hh ht).2.1]
    exact ⟨i,rfl⟩
  apply mem_interior_iff_mem_nhds.mpr
  apply mem_of_superset hN
  rintro _ ⟨t,ht,rfl⟩
  change H (F t) = K
  exact ((hh ht).2.1.trans (congrArg range (funext fun i => hc i t ht))).trans
    ((hh hz).2.1.symm.trans (interior_subset (s:={x | H x = K}) he))

end
end ZilberPink.ScottMotion
