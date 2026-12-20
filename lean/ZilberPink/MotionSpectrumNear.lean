import ZilberPink.MotionSpectrumEquation
import ZilberPink.MotionSpectrumAnalytic

/-!
# A simultaneous intertwiner preserves the full set of traces at nearby specializations
-/

namespace ZilberPink.ScottMotion

open Set Function Filter Matrix Coordinates PathCover Fuchsian Fuchsian.Infinitesimal
open Equations Equations.Filtered PlaneVariation ConjugateReturn AffineLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r l n : ℕ} {P D : Finset ℂ} {x : punctured P} {y : punctured D} {w : ℂ}
    {A : ℂ → Mat r} {L : Mat r} {S : Set (Path x x)}

open ArithmeticKernel FrameTuple GaugeFamily
variable {d : Fin r → ℤ} {h : ℕ} {p q : Vec (h+r*r)} {W : Slots d l → Ring h}
    {s : Fin l → Fin h} {V : Variation (model P) r}

open FreeCoordinates

variable (hp : BasedPresentation W (fun b => b ∘ s) V x p)

include hp in
theorem aligned_spectrum_near (hm : MotionAligns V x) :
    ∀ᶠ t in 𝓝 p, Specialization.Specializes p t →
      spectrumAt (Finset.univ.image (base h r t ∘ s)) x.val (coeff W (base h r t)) =
        spectrumAt P x.val (coeff W (base h r p)) := by
  have hu : ContinuousAt (fun t => base h r t ∘ s) p := (continuous_pi fun i => continuous_apply _).continuousAt
  obtain ⟨k,⟨C⟩⟩ := Specialization.exists_chart p
  obtain ⟨S,hs,hg⟩ := exists_generating_loops _ x
  have hC := hp.chart_aligned (C:=C) (fun _ => rfl) hu hm hs
  have hJ : Tendsto (retract C) (𝓝 p) (𝓝 0) := by
    have h₀ : retract C p = 0 := sub_self _
    exact h₀ ▸ (retract_continuous C).tendsto p
  have hL : (FrameTuple.matrix h r p).det ≠ 0 := by
    obtain ⟨R,he⟩ := hp.realized
    rw [← he];exact initial_det x R
  have hD : Continuous (fun t => (FrameTuple.matrix h r t).det) :=
    (show Continuous (FrameTuple.matrix h r) from continuous_pi fun _ => continuous_pi fun _ => continuous_apply _).matrix_det
  have he : Finset.univ.image (base h r p ∘ s) = P := hp.poles
  have hv := hg.moving hs hp.distinct he
  have h₀ : MovingTests P x S := he ▸ hv.self_of_nhds
  filter_upwards [hJ.eventually (hC univ univ_mem),C.recover,hu.eventually hv,
    hu.eventually (distinct_near hp.distinct),hD.continuousAt.eventually_ne hL] with q hc hr hq hi hN ht
  obtain ⟨M,_,hM,hm⟩ := hc
  have hb : C.g (retract C q) = q := hr ht
  simp only [source,Function.comp_apply,hb,C.center] at hm
  have hd := specializes_denominator (hp.denominator.trans (congrArg polePolynomial he.symm)) hp.distinct hi ht
  rw [spectrumAt_eq_words hq (analytic_equation hd) hN,spectrumAt_eq_words h₀ (analytic_equation hp.denominator) hL,
    wordTrace_transport hM hm]

end
end ZilberPink.ScottMotion
