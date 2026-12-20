import ZilberPink.MotionSpectrumNear

/-!
# Adjusting the initial frame over all nearby arithmetic specializations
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

theorem specialized_frame (hp : BasedPresentation W (fun b => b ∘ s) V x p)
    (hm : MotionAligns V x) {U : Set (Vec (h+r*r))} (hU : U ∈ 𝓝 p) :
    ∀ᶠ t in 𝓝 p, Specialization.Specializes p t →
      ∃ y ∈ U, base h r y = base h r t ∧ IntegralAt W (fun b => b ∘ s) x.val y := by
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
  obtain ⟨T,hT,hf⟩ := nearby_frames hU
  filter_upwards [hf,hJ.eventually (hC T hT),C.recover,hu.eventually hv,
    hu.eventually (distinct_near hp.distinct),hD.continuousAt.eventually_ne hL] with q hh hc hr hq hi hN ht
  obtain ⟨M,hM,hdet,hm⟩ := hc
  have hb : C.g (retract C q) = q := hr ht
  simp only [source,Function.comp_apply,hb,C.center] at hm
  have hd := specializes_denominator (hp.denominator.trans (congrArg polePolynomial he.symm)) hp.distinct hi ht
  refine ⟨_,hh M hM,base_pack _ _,?_⟩
  rw [IntegralAt,base_pack,matrix_pack]
  apply integral_of_intertwiner (V:=V) hq (analytic_equation hd) hN hdet
  obtain ⟨R,hR⟩ := hp.realized
  intro γ hγ
  rw [← R.returnMatrix_eq_betti γ]
  change _ = M * returnMatrix _ γ (initial x R)
  rw [hR]
  exact hm γ hγ
end
end ZilberPink.ScottMotion
