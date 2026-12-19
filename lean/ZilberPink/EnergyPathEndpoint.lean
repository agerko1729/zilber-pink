import ZilberPink.EnergyPath
import ZilberPink.MotionCuspUniform
import ZilberPink.YGEndpoint

/-!
# The common-cutoff criterion along a short word

The generators provide the disks and the cusp scale.
The weak flux estimate, the energy and fiber bounds
and separation on the comparison fiber are inputs.
-/

namespace ZilberPink.PathCover

open Energy Energy.Hermitian Energy.Cut Set MeasureTheory

theorem wordCost_short {q n : ℕ} {t M : ℝ} {b : Parameters}
    (ht : 0 ≤ t) (hM : 0 ≤ M) (hq : (q:ℝ) ≤ b.p)
    (hn : (n:ℝ) ≤ 2*b.d) (hK : 1+t+Real.log (q+1) ≤ b.K) :
    3 * wordCost q n t M + 2 ≤ (7200000 * (M+1) + 2) * b.d * b.p * b.K := by
  have hd := b.hd
  have hp := b.hp
  have hk := b.hK
  have hlog : 0 ≤ Real.log (q+1) := Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 q)
  have h : wordCost q n t M ≤ 1200000*(M+1)*b.p*(2*b.d)*b.K := by
    unfold wordCost
    gcongr
  have hh : 1 ≤ b.d * b.p * b.K := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd hp) hk
  linarith only [h,hh]

variable {P : Finset ℂ} {w : punctured P} {t : ℝ}
  (H : PuncturedLine (puncturedCover P w) P (point w) t)
  {S : Set (FundamentalGroup (punctured P) w)}
  (hS : Generators (puncturedCover P w) P (point w) (sizeScale P.card t) (gapScale P.card t) S)
  (v : List (FundamentalGroup (punctured P) w)) (hv : ∀ a ∈ v, a ∈ alphabet S)
  {Ω : Type*} [TopologicalSpace Ω] [T2Space Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  {π : Ω → punctured P} (hc : IsCoveringMap π) (u : π ⁻¹' {w})
  {μ ν : Measure Ω} {e : Ω → ℝ} {c : Constants} {b : Parameters} {d : ℕ} {T M L : ℝ}

include H hS hv in
theorem word_endpoint_eq (hM : 0 < M)
    (ha : (PlaneAtlas.ofCovering (isOpen_punctured P) hc).EuclideanArea μ)
    (he : (PlaneAtlas.ofCovering (isOpen_punctured P) hc).Regular e) (hp : ∀ x, 0 < e x)
    (hd : (PlaneAtlas.ofCovering (isOpen_punctured P) hc).GradientBound μ e (fun z => M * H.cuspScale.uniformDensity z))
    (hf : (PlaneAtlas.ofCovering (isOpen_punctured P) hc).WeakFlux e ν)
    (hcount : (PlaneAtlas.ofCovering (isOpen_punctured P) hc).LowFibers e
      (Cutoff.depthRegion P H.cuspScale.ε H.cuspScale.R (2*T)) (2*T) d)
    (hdegree : (d:ℝ) ≤ b.d) (hP : (P.card:ℝ) + 1 = b.p) (hT : T = c.multiplier*b.X)
    (hL : ∀ x, |deriv (Cutoff.energy T) x| ≤ L)
    (hu : max (M * (2 * Real.pi)) (2 * (M^2 * (160 * P.card)) * L) ≤ c.upper)
    (hr : (16:ℝ)*8 = c.step) (hstart : e u.val = b.E)
    (hn : 3*wordCost P.card v.length t M+2 ≤ c.count*b.d*b.p*b.K)
    {Y : Type*} {proj : Ω → Y} (hl : proj u.val = proj (hc.monodromy v.prod.toPath u).val)
    (hi : {x | proj x = proj u.val ∧ e x ≤ 2*T}.Subsingleton) :
    hc.monodromy v.prod.toPath u = u := by
  have hpos : 0 < T := by
    have hm : 1 ≤ c.multiplier := le_max_left _ _
    rw [hT]
    exact mul_pos (zero_lt_one.trans_le hm) (zero_lt_one.trans_le b.X_one_le)
  obtain ⟨ψ,hcut,hψ⟩ := H.cuspScale.exists_uniform_cutoff hpos hM
  obtain ⟨l,γ,D,h₀,h₁,hγ,hπ,hdom,hone,hsmall,hcost⟩ := uniform_word_disks H hS v hv hc u hM.le hpos.le hψ
  rw [hP] at hcut
  have hg := D.endpoint_eq (isOpen_punctured P) hc ha he hp hd hf hcut hcount hdegree hT hL hu hr
    D.le hγ hπ hdom hone hsmall (h₀.symm ▸ hstart) (by linarith only [hcost,hn])
    (proj := proj) (by rw [h₀,h₁,hl]) (h₀.symm ▸ hi)
  exact Subtype.ext (h₁.symm.trans (hg.trans h₀))

end ZilberPink.PathCover
