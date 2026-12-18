import ZilberPink.Atlas
import Mathlib.Analysis.Analytic.Constructions

/-!
# Independence of the period derivative

For two moving frames of the same filtered vector space, the transition
and its derivative have zero entries in all positions that lower the
filtration. The product rule then identifies the kernels of the two
flag derivatives. We also compare the kernels across markings.
-/

namespace ZilberPink.Coordinates

open Filter
open scoped Topology

variable {r d : ℕ}

/-- Directions killed by the derivative of the flag of an adapted frame. -/
def flagKernel (a : Fin r → ℤ) (B : Vec d → Mat r) : Set (Vec d) :=
  {v | ∀ j, (fun u => tangent B v u j) ∈ step a (B 0) (a j)}

variable {a b : Fin r → ℤ} {A B : Vec d → Mat r}

private theorem analytic_det_frame (ha : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0) :
    AnalyticAt ℂ (fun t => (A t).det) 0 := by
  simp_rw [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply AnalyticAt.mul analyticAt_const
  exact Finset.analyticAt_fun_prod _ fun i _ => ha (σ i) i

private theorem analytic_inverse_frame (ha : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0)
    (ha0 : (A 0).det ≠ 0) (i j : Fin r) :
    AnalyticAt ℂ (fun t => (A t)⁻¹ i j) 0 := by
  have hh : AnalyticAt ℂ (fun t => (A t).adjugate i j) 0 := by
    simp_rw [Matrix.adjugate_apply]
    apply analytic_det_frame
    intro u v
    simp_rw [Matrix.updateRow_apply]
    by_cases h : u = j
    · simp only [if_pos h]; exact analyticAt_const
    · simp only [if_neg h]; exact ha u v
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact ((analytic_det_frame ha).inv ha0).mul hh

private theorem analytic_mul_frame
    (ha : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0)
    (hb : ∀ i j, AnalyticAt ℂ (fun t => B t i j) 0) (i j : Fin r) :
    AnalyticAt ℂ (fun t => (A t * B t) i j) 0 := by
  simp_rw [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => (ha i k).fun_mul (hb k j)

private theorem tangent_mul_frame
    (ha : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0)
    (hb : ∀ i j, AnalyticAt ℂ (fun t => B t i j) 0) (v : Vec d) :
    tangent (fun t => A t * B t) v = A 0 * tangent B v + tangent A v * B 0 := by
  ext i j
  simp only [tangent, Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  rw [fderiv_fun_sum (fun k _ => ((ha i k).fun_mul (hb k j)).differentiableAt),
    ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [fderiv_fun_mul (ha i k).differentiableAt (hb k j).differentiableAt]
  simp [mul_comm]

private theorem tangent_congr_frame (h : A =ᶠ[𝓝 (0 : Vec d)] B) (v : Vec d) :
    tangent A v = tangent B v := by
  ext i j
  have he : (fun t => A t i j) =ᶠ[𝓝 (0 : Vec d)] (fun t => B t i j) :=
    h.mono (fun _ ht => congrArg (fun T => T i j) ht)
  unfold tangent
  rw [he.fderiv_eq]

/-- Changing the adapted frame, even with a different enumeration of
Hodge indices, preserves vanishing of the flag derivative. -/
theorem flagKernel_subset
    (ha : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0) (ha0 : (A 0).det ≠ 0)
    (hb : ∀ i j, AnalyticAt ℂ (fun t => B t i j) 0)
    (heq : ∀ᶠ t in 𝓝 (0 : Vec d), ∀ p, step a (A t) p = step b (B t) p) :
    flagKernel a A ⊆ flagKernel b B := by
  let C := fun t => (A t)⁻¹ * B t
  have hc : ∀ i j, AnalyticAt ℂ (fun t => C t i j) 0 :=
    analytic_mul_frame (analytic_inverse_frame ha ha0) hb
  have hu : ∀ᶠ t in 𝓝 (0 : Vec d), IsUnit (A t).det :=
    ((analytic_det_frame ha).continuousAt.eventually_ne ha0).mono
      (fun _ h => isUnit_iff_ne_zero.mpr h)
  have hprod : B =ᶠ[𝓝 (0 : Vec d)] fun t => A t * C t := by
    filter_upwards [hu] with t ht
    unfold C
    rw [← mul_assoc, Matrix.mul_nonsing_inv _ ht, one_mul]
  have hz (i j : Fin r) (hij : a i < b j) :
      (fun t => C t i j) =ᶠ[𝓝 (0 : Vec d)] (fun _ => (0 : ℂ)) := by
    filter_upwards [hu, heq] with t ht he
    have hm := column_mem_step b (B t) j
    rw [← he] at hm
    exact (mem_step_iff a (A t) ht _ _).mp hm i hij.not_ge
  intro v hv j
  rw [← heq.self_of_nhds]
  apply (mem_step_iff a (A 0) hu.self_of_nhds _ _).mpr
  intro i hi
  change ((A 0)⁻¹ * tangent B v) i j = 0
  have hd : tangent C v i j = 0 := by
    unfold tangent
    rw [(hz i j (lt_of_not_ge hi)).fderiv_eq]
    simp
  rw [tangent_congr_frame hprod v, tangent_mul_frame ha hc, mul_add, ← mul_assoc,
    Matrix.nonsing_inv_mul _ hu.self_of_nhds, one_mul, ← mul_assoc, Matrix.add_apply, hd, zero_add,
    Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : a k < b j
  · have h₀ : C 0 k j = 0 := (hz k j hk).self_of_nhds
    rw [h₀, mul_zero]
  · have hik : ¬ a k ≤ a i := not_le_of_gt ((lt_of_not_ge hi).trans_le (le_of_not_gt hk))
    have h₁ : ((A 0)⁻¹ * tangent A v) i k = 0 :=
      (mem_step_iff a (A 0) hu.self_of_nhds _ _).mp (hv k) i hik
    rw [h₁, zero_mul]

theorem flagKernel_eq
    (ha : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0) (ha0 : (A 0).det ≠ 0)
    (hb : ∀ i j, AnalyticAt ℂ (fun t => B t i j) 0) (hb0 : (B 0).det ≠ 0)
    (heq : ∀ᶠ t in 𝓝 (0 : Vec d), ∀ p, step a (A t) p = step b (B t) p) :
    flagKernel a A = flagKernel b B :=
  Set.Subset.antisymm (flagKernel_subset ha ha0 hb heq)
    (flagKernel_subset hb hb0 ha (heq.mono (fun _ ht p => (ht p).symm)))

theorem HorizontalFrame.flagKernel_eq {H : Vec d → Mat r}
    (ha : HorizontalFrame a H A) (hb : HorizontalFrame a H B) :
    flagKernel a A = flagKernel a B :=
  Coordinates.flagKernel_eq ha.analytic ha.flags.self_of_nhds.1
    hb.analytic hb.flags.self_of_nhds.1
    ((ha.flags.and hb.flags).mono (fun _ ht p => (ht.1.2 p).trans (ht.2.2 p).symm))

private theorem step_left (a : Fin r → ℤ) (L T : Mat r) (p : ℤ) :
    step a (L * T) p = L.mulVec '' step a T p := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨T.mulVec u, ⟨u, hu, rfl⟩, Matrix.mulVec_mulVec ..⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, (Matrix.mulVec_mulVec ..).symm⟩

/-- Constant rational changes of marking preserve the kernel, including
when the two holomorphic frames are chosen independently. -/
theorem RationalChange.flagKernel_eq (e : RationalChange r)
    (ha : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0) (ha0 : (A 0).det ≠ 0)
    (hb : ∀ i j, AnalyticAt ℂ (fun t => B t i j) 0) (hb0 : (B 0).det ≠ 0)
    (heq : ∀ᶠ t in 𝓝 (0 : Vec d), ∀ p, e.l.mulVec '' step a (A t) p = step b (B t) p) :
    flagKernel a A = flagKernel b B := by
  let L := fun _ : Vec d => e.l
  let C := fun t => L t * A t
  have hl : ∀ i j, AnalyticAt ℂ (fun t => L t i j) 0 := fun _ _ => analyticAt_const
  have hC0 : (C 0).det ≠ 0 := by
    rw [show C 0 = e.l * A 0 from rfl, Matrix.det_mul]
    exact mul_ne_zero (Matrix.det_ne_zero_of_left_inverse e.vl) ha0
  have he : flagKernel a C = flagKernel b B :=
    Coordinates.flagKernel_eq (analytic_mul_frame hl ha) hC0 hb hb0
      (heq.mono fun t ht p => (step_left a e.l (A t) p).trans (ht p))
  have hinj : Function.Injective e.l.mulVec := by
    intro x y h
    have hh := congrArg e.v.mulVec h
    simpa only [Matrix.mulVec_mulVec, e.vl, Matrix.one_mulVec] using hh
  rw [← he]
  ext v
  have hl0 : tangent L v = 0 := by ext i j; simp [tangent, L]
  have ht : tangent C v = e.l * tangent A v := by
    unfold C
    rw [tangent_mul_frame hl ha, hl0, zero_mul, add_zero]
  change (∀ j, _) ↔ (∀ j, _)
  apply forall_congr'
  intro j
  rw [ht, show C 0 = e.l * A 0 from rfl, step_left]
  change _ ↔ e.l.mulVec (fun u => tangent A v u j) ∈ e.l.mulVec '' step a (A 0) (a j)
  constructor
  · exact fun hv => ⟨_, hv, rfl⟩
  · rintro ⟨w, hw, he'⟩
    exact hinj he' ▸ hw

variable {X : Type*} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {f : Vec d → X}

/-- A holomorphic plot pulls back classical neighborhoods to
neighborhoods of the origin, even when they use different affine charts. -/
theorem ProjectiveModel.Plot.eventually_of_near (hf : M.Plot f) {P : X → Prop}
    (hP : M.Near (f 0) P) : ∀ᶠ t in 𝓝 (0 : Vec d), P (f t) := by
  obtain ⟨j, hj, ha⟩ := hf
  obtain ⟨k, hk, U, hU, hu⟩ := hP
  let g := M.chart j ∘ f
  have hgi (i : Fin n) : ContinuousAt (fun t => g t i) 0 :=
    continuousAt_pi.mp ha.continuousAt i
  have hkg : g 0 k ≠ 0 := div_ne_zero hk hj.self_of_nhds
  have hq : ContinuousAt (fun t i => g t i / g t k) 0 :=
    continuousAt_pi.mpr (fun i => (hgi i).div (hgi k) hkg)
  have he : M.chart k ∘ f =ᶠ[𝓝 (0 : Vec d)] fun t i => g t i / g t k := by
    filter_upwards [hj] with t ht
    funext i
    exact (div_div_div_cancel_right₀ ht _ _).symm
  have hv : ∀ᶠ t in 𝓝 (0 : Vec d), M.chart k (f t) ∈ U :=
    (hq.congr_of_eventuallyEq he).eventually hU
  filter_upwards [hv, (hgi k).eventually_ne hkg] with t ht hne
  apply hu (f t) _ ht
  intro hz
  exact hne (by simp [g, ProjectiveModel.chart, hz])

namespace Variation

variable (V : Variation M r) {i j : X}

/-- Any two horizontal lifts of a plot into local markings have the
same derivative kernel. Local constancy freezes the integral transition
at the center of the plot. -/
theorem chart_flagKernel (hf : M.Plot f) (hi : f 0 ∈ V.patch i) (hj : f 0 ∈ V.patch j)
    (ha : HorizontalFrame V.label (V.H j ∘ f) A) (hb : HorizontalFrame V.label (V.H i ∘ f) B) :
    flagKernel V.label A = flagKernel V.label B := by
  let e := V.transition hi hj
  apply e.flagKernel_eq ha.analytic ha.flags.self_of_nhds.1 hb.analytic hb.flags.self_of_nhds.1
  filter_upwards [hf.eventually_of_near (V.openPatch i _ hi),
    hf.eventually_of_near (V.openPatch j _ hj),
    hf.eventually_of_near (V.locallyConstant i j _ hi hj), ha.flags, hb.flags]
    with t hti htj hconst hA hB
  intro p
  rw [hA.2, hB.2]
  have hm : ∀ q, e.l.mulVec '' piece V.label (V.H j (f t)) q = piece V.label (V.H i (f t)) q := by
    intro q
    have hh := V.compatibility i j (f t) hti htj q
    rwa [hconst] at hh
  exact e.step_image (V.polarized j _ htj).basis (V.polarized i _ hti).basis hm p

/-- In the period test only the plot is existential. For that plot the
injectivity test works in every marking at its center and every adapted
horizontal frame. Existence of such frames comes from transversality. -/
theorem periodTest_iff_all_frames (Z : Set X) (k : ℕ) :
    V.periodTest Z k ↔ ∃ f : Vec k → X, M.Plot f ∧ (∀ᶠ t in 𝓝 (0 : Vec k), f t ∈ Z) ∧
      ∀ i, f 0 ∈ V.patch i → ∀ B, HorizontalFrame V.label (V.H i ∘ f) B →
        flagKernel V.label B ⊆ {0} := by
  constructor
  · rintro ⟨j, f, A, hf, hz, ha, hk⟩
    refine ⟨f, hf, hz.mono (fun _ ht => ht.2), ?_⟩
    intro i hi B hb
    rw [← V.chart_flagKernel hf hi hz.self_of_nhds.1 ha hb]
    exact hk
  · rintro ⟨f, hf, hz, hk⟩
    have hi := V.covers (f 0)
    have hp := hf.eventually_of_near (V.openPatch _ _ hi)
    obtain ⟨B, hb⟩ := V.transversality (f 0) k f hf hp
    exact ⟨f 0, f, B, hf, hp.and hz, hb, hk (f 0) hi B hb⟩

end Variation
end ZilberPink.Coordinates
