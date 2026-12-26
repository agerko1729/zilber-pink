import ZilberPink.Spectrum.Presentations.Truncation
import ZilberPink.VolumeLawsComplete
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Presentations in the metric completion

An integrable bound for the two shifted gains against the
anchor makes truncations Cauchy. No real volume or law
for the original presentation is assumed. See §B3 of
OpenAI, *Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation.Shifted
open Set Filter MeasureTheory UniformSpace
open scoped Topology
noncomputable section

private theorem integral_tail {Y : Type*} [Lattice Y] (V : Transport.Volume Y)
    (x y : Y) {r : ℝ} (hr : 0 ≤ r) {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
    (hpos : ∀ t, 0 ≤ t → 0 ≤ f t) (h : ∀ t, 0 ≤ t → V.F x y t ≤ f (r+t)) :
    V.U x y 0 ≤ 2 * ∫ t in Ioi r, f t := by
  let b := (V.cover y x).choose
  have hp : ∀ᵐ t ∂MeasureTheory.volume.restrict (Ioi r), 0 ≤ f t :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht => hpos t (hr.trans ht.le)
  by_cases hb : b ≤ 0
  · rw [V.U_zero x y ((V.cover y x).choose_spec.trans (V.order x hb))]
    exact mul_nonneg zero_le_two (integral_nonneg_of_ae hp)
  have hb' : r ≤ r+b := le_add_of_nonneg_right (le_of_not_ge hb)
  have hi := hf.mono_set (Ioi_subset_Ioi hr)
  have he : (∫ t in 0..b, V.F x y t) = ∫ t in r..r+b, V.F x y (t-r) := by
    rw [intervalIntegral.integral_comp_sub_right,sub_self,add_sub_cancel_left]
  unfold Transport.Volume.U
  rw [he,intervalIntegral.integral_of_le hb']
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  refine (setIntegral_mono_on ?_ (hi.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc ?_).trans
    (setIntegral_mono_set hi hp Ioc_subset_Ioi_self.eventuallyLE)
  · exact ((V.F_continuous x y).comp (continuous_id.sub continuous_const)).integrableOn_Ioc
  intro t ht
  simpa only [add_sub_cancel] using h (t-r) (sub_nonneg.mpr ht.1.le)

variable {α : Type*} {L : Ultrafilter α} {X : Type*} [Lattice X] (T : Shifted L X) (O x : X)
local notation "c" => Asymptotic.const (L : Filter α)
local notation "𝒱" => Shifted.volume T O

/-- An integrable envelope is enough. Its values are only used
at nonnegative thresholds. -/
structure Tails where
  f : ℝ → ℝ
  integrable : IntegrableOn f (Ioi 0)
  vanishes : Tendsto f atTop (𝓝 0)
  forward : ∀ t, 0 ≤ t → T.call O x t ≤ c (f t)
  reverse : ∀ t, 0 ≤ t → T.call x O t ≤ c (f t)

variable {T O x} (H : T.Tails O x)

theorem Tails.nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ H.f t := by
  rw [← Asymptotic.const_le (L : Filter α),map_zero]
  exact (T.gain_nonneg _ _).trans (H.forward t ht)

theorem Tails.clip_bound {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    (𝒱).E (T.clip O x r) (T.clip O x s) ≤ 4 * ∫ t in Ioi r, H.f t := by
  let u := T.clip O x r
  let v := T.clip O x s
  have h₁ : (𝒱).U u v 0 ≤ 2 * ∫ t in Ioi r, H.f t := by
    apply integral_tail _ _ _ hr H.integrable H.nonneg
    intro t ht
    rw [← Asymptotic.const_le (L : Filter α),T.const_test O]
    exact (T.clip_forward O x hrs ht).trans (H.forward _ (add_nonneg hr ht))
  have h₂ : (𝒱).U v u 0 ≤ 2 * ∫ t in Ioi r, H.f t := by
    apply integral_tail _ _ _ hr H.integrable H.nonneg
    intro t ht
    rw [← Asymptotic.const_le (L : Filter α),T.const_test O]
    exact (T.clip_reverse O x hr hrs ht).trans (H.reverse _ (add_nonneg hr ht))
  exact (add_le_add h₁ h₂).trans_eq (by ring)

/-- Completion for the distance from integrated gains. -/
def Complete (T : Shifted L X) (O : X) :=
  letI := (T.volume O).metric
  Completion (T.Bounded O)

instance (T : Shifted L X) (O : X) : MetricSpace (T.Complete O) :=
  letI := (T.volume O).metric
  (inferInstance : MetricSpace (Completion (T.Bounded O)))

instance (T : Shifted L X) (O : X) : CompleteSpace (T.Complete O) :=
  letI := (T.volume O).metric
  (inferInstance : CompleteSpace (Completion (T.Bounded O)))

def includePoint (T : Shifted L X) (O : X) (u : T.Bounded O) : T.Complete O :=
  letI := (T.volume O).metric
  (u : Completion (T.Bounded O))

def laws (T : Shifted L X) (O : X) : Transport.RelativeLaws (T.Complete O) :=
  (T.volume O).completed_laws.2.exists.choose

theorem laws_include (u v : T.Bounded O) :
    (T.laws O).law (T.includePoint O u) (T.includePoint O v) = (𝒱).law u v :=
  (T.volume O).completed_laws.2.exists.choose_spec u v

theorem dist_include (u v : T.Bounded O) :
    dist (T.includePoint O u) (T.includePoint O v)^2 = (𝒱).E u v := by
  rw [← (T.laws O).second,laws_include,(𝒱).second]

def clips (T : Shifted L X) (O x : X) (n : ℕ) := T.includePoint O (T.clip O x n)

include H in
theorem Tails.converges : ∃ u, Tendsto (T.clips O x) atTop (𝓝 u) := by
  apply cauchySeq_tendsto_of_complete
  have ht : Tendsto (fun n : ℕ => 4 * ∫ t in Ioi (n:ℝ), H.f t) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_integral_Ioi_zero (f:=H.f) (μ:=MeasureTheory.volume) tendsto_natCast_atTop_atTop).const_mul 4
  refine Metric.cauchySeq_iff.mpr fun ε he => ?_
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (sq_pos_of_pos he)))
  have h (m n : ℕ) (hm : N ≤ m) (hmn : m ≤ n) : dist (T.clips O x m) (T.clips O x n) < ε := by
    apply (sq_lt_sq₀ dist_nonneg he.le).mp
    rw [clips,clips,dist_include]
    exact (H.clip_bound (Nat.cast_nonneg _) (Nat.cast_le.mpr hmn)).trans_lt (hN _ hm)
  refine ⟨N,fun m hm n hn => ?_⟩
  rcases le_total m n with h₁|h₂
  · exact h m n hm h₁
  rw [dist_comm]
  exact h n m hn h₂

/-- The point of the completion is independent of the envelope. -/
def Tails.point := H.converges.choose

theorem Tails.limit : Tendsto (T.clips O x) atTop (𝓝 H.point) := H.converges.choose_spec

theorem Tails.point_eq (H' : T.Tails O x) : H.point = H'.point :=
  tendsto_nhds_unique H.limit H'.limit

private theorem contains_limit {z : Asymptotic (L : Filter α)} {q e : ℕ → ℝ} {a : ℝ}
    (hq : Tendsto q atTop (𝓝 a)) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ n, z ≤ c (q n + e n) ∧ c (q n) ≤ z + c (e n)) : z = c a := by
  have h₀ : c (q 0 - e 0) ≤ z := by
    rw [map_sub,sub_le_iff_le_add]
    exact (h 0).2
  obtain ⟨r,rfl⟩ := Asymptotic.exists_limit L z h₀ (h 0).1
  apply congrArg
  have hm n := h n
  simp only [← map_add,Asymptotic.const_le] at hm
  have hx : r ≤ a+0 := ge_of_tendsto (hq.add he) (Eventually.of_forall fun n => (hm n).1)
  have hy : a ≤ r+0 := le_of_tendsto_of_tendsto hq (he.const_add r)
    (Eventually.of_forall fun n => (hm n).2)
  linarith

theorem Tails.call_eq {y : X} (J : T.Tails O y) (a : ℝ) :
    T.call x y a = c (((T.laws O).law H.point J.point).test false a) := by
  let q := fun n => ((T.laws O).law (T.clips O x n) (T.clips O y n)).test false a
  have hq : Tendsto q atTop (𝓝 (((T.laws O).law H.point J.point).test false a)) :=
    ((T.laws O).continuous_test a).continuousAt.tendsto.comp (H.limit.prodMk_nhds J.limit)
  let e := fun n : ℕ => H.f n + J.f n
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [zero_add,Function.comp_def] using (H.vanishes.add J.vanishes).comp tendsto_natCast_atTop_atTop
  refine contains_limit hq he fun n => ?_
  let u := T.clip O x n
  let v := T.clip O y n
  have hg : c (q n) = T.call u.val v.val a := by
    unfold q clips
    rw [laws_include,(𝒱).test,T.const_test]
    rfl
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  rw [map_add,hg,show c (e n) = c (H.f n) + c (J.f n) from map_add _ _ _,← add_assoc,← add_assoc]
  constructor
  · exact (T.call_compare x y u.val v.val a).trans
      (add_le_add (add_le_add le_rfl ((T.gain_clip O x n).trans (H.reverse _ hn)))
        ((T.clip_gain O y n).trans (J.forward _ hn)))
  exact (T.call_compare u.val v.val x y a).trans
    (add_le_add (add_le_add le_rfl ((T.clip_gain O x n).trans (H.forward _ hn)))
      ((T.gain_clip O y n).trans (J.reverse _ hn)))

end
end ZilberPink.Spectrum.Presentation.Shifted
