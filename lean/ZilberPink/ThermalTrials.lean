import ZilberPink.ThermalReaders
import ZilberPink.YYProbabilityTests

namespace ZilberPink.Thermal

open Set Function Filter
open scoped Topology
noncomputable section
universe u

open MeasureTheory Transport.Replica

/-- The marginal laws are prescribed. The two readings of the trial
can be dependent. The common center is chosen before either reading. -/
structure Pair {X : Type u} [MeasurableSpace X] (ν : Measure X)
    (error : X → ℝ) (t : Scale) (C : ℝ) where
  Ω : Type u
  measurableSpace : MeasurableSpace Ω
  μ : Measure Ω
  prob : IsProbabilityMeasure μ
  I : Type
  S : Sectors μ I
  bridge : S.Bridge
  vol : Ω → ℝ
  limit : ∀ x, Tendsto (fun h => S.normalized h x) atTop (𝓝 (vol x))
  R : ℝ
  fits : S.Fits t C R
  left : Reader μ ν t.delta
  right : Reader μ ν t.delta
  bound : ∀ᵐ x ∂ν, error x ≤
    (|vol (left.read x) - S.spectrum.center| + |vol (right.read x) - S.spectrum.center|) / R

attribute [instance] Pair.measurableSpace Pair.prob

theorem Pair.estimate {X : Type u} [MeasurableSpace X] {ν : Measure X} {e : X → ℝ}
    {t : Scale} {C : ℝ} (A : Pair ν e t C) (he : Integrable e ν) :
    (∫ x, e x ∂ν) ≤ 12*C^2*t.rate := by
  obtain ⟨hi,hu⟩ := A.S.reader_error A.bridge A.limit A.fits A.left
  obtain ⟨hj,hv⟩ := A.S.reader_error A.bridge A.limit A.fits A.right
  have hl := integral_mono_ae he (hi.add hj) (A.bound.mono fun x hx => by
    simpa only [add_div,Pi.add_apply] using hx)
  rw [integral_add' hi hj] at hl
  linarith only [hl,hu,hv]

/-- The constant and the outer threshold can depend on the test.
Only the inner threshold can depend also on the replica. -/
theorem smallMeans {I B : Type*} {l : Filter I} {u : Ultrafilter B} {P : I → Trials B}
    {s : I → Scale} (hc : Tendsto (fun i => (s i).cost) l (𝓝 0))
    (h : ∀ j, ∃ C : ℝ, ∀ᶠ i in l, ∀ n, ∀ᶠ b in (u : Filter B),
      Nonempty (Pair ((P i).μ b) ((P i).error j n b) (s i) C)) :
    SmallMeans l u P := by
  intro j ε he
  obtain ⟨C,hC⟩ := h j
  have ht := hc.const_mul (24*C^2)
  rw [mul_zero] at ht
  filter_upwards [hC,ht.eventually (gt_mem_nhds he)] with i hi he'
  intro n
  filter_upwards [hi n] with b hb
  obtain ⟨A⟩ := hb
  unfold Trials.mean
  refine (A.estimate ((P i).integrable j n b)).trans ?_
  linarith only [he',mul_le_mul_of_nonneg_left (s i).rate_le (sq_nonneg C)]

end
end ZilberPink.Thermal
