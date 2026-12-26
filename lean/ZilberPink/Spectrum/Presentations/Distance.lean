import ZilberPink.Spectrum.Presentations.Bounded
import ZilberPink.VolumeLawsComplete
import ZilberPink.MidpointChoice
import ZilberPink.Spectrum.Hadamard

/-!
# Metric separation and the completion of a volume lattice

The first absolute moment is bounded by the square root of the
second. Thus zero distance makes both directed gains vanish.
Strict increase of the valuation then separates the points.

See §B3 of OpenAI, *Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Transport.Volume
noncomputable section
variable {X : Type*} [Lattice X] (V : Volume X)

theorem gain_le_dist (x y : X) :
    letI := V.metric
    V.gain x y ≤ dist x y := by
  letI := V.metric
  have h := V.relative.zero_bound x y
  change (V.law x y).test false 0 ≤ dist x y at h
  rwa [V.test,F,V.zero] at h

@[instance_reducible]
def separatedMetric (hv : StrictMono V.v) : MetricSpace X where
  toPseudoMetricSpace := V.metric
  eq_of_dist_eq_zero {x y} h := by
    letI := V.metric
    have le_of_zero {a b : X} (he : dist a b = 0) : b ≤ a := by
      by_contra hn
      have ha : a < a ⊔ b := lt_of_le_of_ne le_sup_left fun h => hn (h ▸ le_sup_right)
      exact (sub_pos.mpr (hv ha)).not_ge ((V.gain_le_dist a b).trans_eq he)
    exact le_antisymm (le_of_zero ((dist_comm _ _).trans h)) (le_of_zero h)

end
end ZilberPink.Transport.Volume

namespace ZilberPink.Spectrum.Presentation.Shifted
noncomputable section
variable {α X : Type*} {L : Ultrafilter α} [Lattice X] (T : Shifted L X) (O : X)

@[instance_reducible]
def metric (hv : StrictMono T.v) : MetricSpace (T.Bounded O) :=
  (T.volume O).separatedMetric (T.volume_strictMono O hv)

end
end ZilberPink.Spectrum.Presentation.Shifted

namespace ZilberPink.Spectrum.Curvature
open Trace.Rectangle Set Filter
open scoped Topology
variable {X : Type*} [MetricSpace X] {x y p q : X} {s t : ℝ}

private def Comparison (x y : X) (s : ℝ) (p : X) :=
  ∀ z, dist z p ^ 2 ≤ (1-s) * dist z x ^ 2 + s * dist z y ^ 2 - s*(1-s) * dist x y ^ 2

private theorem Comparison.splits (hp : Comparison x y s p) (hs : s ∈ Icc 0 1) :
    Splits s x y p := by
  have h₁ := hp x
  have h₂ := hp y
  rw [dist_self] at h₁
  rw [dist_self,dist_comm y x,dist_comm y p] at h₂
  have ha : dist x p ≤ s * dist x y :=
    (sq_le_sq₀ dist_nonneg (mul_nonneg hs.1 dist_nonneg)).mp (by linarith only [h₁])
  have hb : dist p y ≤ (1-s) * dist x y :=
    (sq_le_sq₀ dist_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) dist_nonneg)).mp
      (by linarith only [h₂])
  constructor <;> linarith only [ha,hb,dist_triangle x p y]

private theorem Comparison.distance (hp : Comparison x y s p) (hs : s ∈ Icc 0 1)
    (hq : Splits t x y q) : dist p q = |s-t| * dist x y := by
  apply le_antisymm
  · have he := hp q
    rw [dist_comm q p,dist_comm q x,hq.1,hq.2] at he
    apply (sq_le_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).mp
    rw [mul_pow,sq_abs]
    linarith only [he]
  have hl := abs_dist_sub_le p q x
  rwa [dist_comm p x,dist_comm q x,(hp.splits hs).1,hq.1,← sub_mul,abs_mul,
    abs_of_nonneg dist_nonneg] at hl

private theorem Comparison.half (H : HasMidpoints X)
    (hp : Comparison x y s p) (hs : s ∈ Icc 0 1) (hq : Comparison x y t q) (ht : t ∈ Icc 0 1) :
    Comparison x y ((s+t)/2) (H.half p q) := by
  intro z
  have he := H.mid p q z
  rw [hp.distance hs (hq.splits ht),mul_pow,sq_abs,dist_comm (H.half p q) z,
    dist_comm p z,dist_comm q z] at he
  linarith only [he,hp z,hq z]

private theorem approximate_comparison (H : HasMidpoints X) (x y : X) (n : ℕ)
    (t : ℝ) (ht : t ∈ Icc 0 1) :
    ∃ (s : ℝ) (p : X), s ∈ Icc 0 1 ∧ Comparison x y s p ∧ |s-t| ≤ (1/2:ℝ)^n := by
  have h0 : Comparison x y 0 x := by intro z; simp
  have h1 : Comparison x y 1 y := by intro z; simp
  induction n generalizing t with
  | zero =>
    refine ⟨0,x,by simp,h0,?_⟩
    simpa only [zero_sub,abs_neg,abs_of_nonneg ht.1,pow_zero] using ht.2
  | succ n ih =>
    obtain ⟨u,v,hu,hv,he⟩ : ∃ (u : ℝ) (v : X),
        u ∈ Icc 0 1 ∧ Comparison x y u v ∧ 2*t-u ∈ Icc 0 1 := by
      rcases le_total (2*t) 1 with h | h
      · exact ⟨0,x,by simp,h0,by linarith only [ht.1],by linarith only [h]⟩
      · exact ⟨1,y,by simp,h1,by linarith only [h],by linarith only [ht.2]⟩
    obtain ⟨s,p,hs,hp,hb⟩ := ih _ he
    refine ⟨(s+u)/2,H.half p v,⟨by linarith only [hs.1,hu.1],by linarith only [hs.2,hu.2]⟩,
      Comparison.half H hp hs hv hu,?_⟩
    rw [abs_le] at hb
    rw [pow_succ,abs_le]
    constructor <;> linarith only [hb.1,hb.2]

private theorem exists_comparison [CompleteSpace X] (H : HasMidpoints X) (x y : X)
    (t : ℝ) (ht : t ∈ Icc 0 1) : ∃ p : X, Comparison x y t p := by
  choose s p hs hp he using fun n => approximate_comparison H x y n t ht
  have ha : Tendsto s atTop (𝓝 t) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) he
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hd (i j) : dist (p i) (p j) = dist (s i * dist x y) (s j * dist x y) := by
    rw [(hp i).distance (hs i) ((hp j).splits (hs j)),Real.dist_eq,← sub_mul,abs_mul,
      abs_of_nonneg dist_nonneg]
  have hc : CauchySeq p := by
    rw [Metric.cauchySeq_iff]
    simpa only [hd] using Metric.cauchySeq_iff.mp (ha.mul_const (dist x y)).cauchySeq
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨v,fun z => ?_⟩
  have hh : Continuous (fun r : ℝ =>
      (1-r) * dist z x ^ 2 + r * dist z y ^ 2 - r*(1-r) * dist x y ^ 2) := by fun_prop
  exact le_of_tendsto_of_tendsto' ((tendsto_const_nhds.dist hv).pow 2)
    (hh.continuousAt.tendsto.comp ha) (fun i => hp i z)

/-- The squared midpoint inequality extends to all segment parameters by
bisection. Completeness supplies the points at limiting parameters. -/
theorem cat0_of_midpoints [CompleteSpace X] (H : HasMidpoints X) : CAT0 X := by
  constructor
  · intro x y
    have h (t : ℝ) : ∃ p, t ∈ Icc 0 1 → Comparison x y t p := by
      by_cases ht : t ∈ Icc 0 1
      · obtain ⟨p,hp⟩ := exists_comparison H x y t ht
        exact ⟨p,fun _ => hp⟩
      exact ⟨x,fun h => (ht h).elim⟩
    choose g hg using h
    refine ⟨g,?_,?_,fun s hs t ht => (hg s hs).distance hs ((hg t ht).splits ht)⟩
    · simpa [eq_comm] using ((hg 0 (by simp)).splits (by simp)).1
    simpa using ((hg 1 (by simp)).splits (by simp)).2
  intro x y z m t ht hm
  obtain ⟨p,hp⟩ := exists_comparison H x y t ht
  have he : p = m := by simpa using hp.distance ht hm
  exact he ▸ hp z

end ZilberPink.Spectrum.Curvature

namespace ZilberPink.Transport.Volume

/-- Separation of the original volume lattice is unnecessary here. -/
theorem completion_cat0 {X : Type*} [Lattice X] (V : Volume X) :
    letI := V.metric
    Spectrum.Curvature.CAT0 (UniformSpace.Completion X) := by
  letI := V.metric
  exact Spectrum.Curvature.cat0_of_midpoints V.completion

end ZilberPink.Transport.Volume
