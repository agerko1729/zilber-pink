import ZilberPink.BoundaryPositivityScale
import ZilberPink.BoundaryPositivityIntersection
import ZilberPink.BoundaryPositivitySteps

/-! A single grading controls a joint limit of rescaled flags. -/

namespace ZilberPink.Coordinates.BoundaryPositivity

open Matrix Module Filter WeightEstimate HodgeMinors
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {a : Fin r → ℤ} {N L H : Mat r} (D : Chains N) {α : Type*}
  {l : Filter α} {s : α → ℝ} {B F : α → Mat r}

theorem Rapid.tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {u : α → E}
    (h : Rapid l s u) : Tendsto u l (𝓝 0) := by
  simpa only [zpow_zero,one_smul] using h 0

def normalized (D : Chains N) (s : ℝ) (F : Mat r) := phase N Complex.I * D.dilation s * F

theorem lift_scaled (hs : Tendsto s l atTop) (hL : L.det ≠ 0) (hb : Tendsto B l (𝓝 L))
    (he : Rapid l s (fun x => F x-B x)) (hl : D.LimitFlag a L H) (p : ℤ)
    (hd : ∀ k ∈ D.weights, ∀ᶠ x in l, D.stepDim a L p k ≤ D.stepDim a (B x) p k)
    {v : Vec r} (hv : v ∈ step a H p) :
    ∃ V : α → Vec r, Tendsto V l (𝓝 v) ∧ ∀ᶠ x in l, V x ∈ step a (normalized D (s x) (F x)) p := by
  let P := phase N Complex.I
  let u := P⁻¹.mulVec v
  have hu : P.mulVec u = v := by
    rw [show u = _ from rfl,mulVec_mulVec,P.mul_nonsing_inv (isUnit_iff_ne_zero.mpr (phase_det N Complex.I)),one_mulVec]
  have hk (k : ℤ) : ∃ V : α → Vec r, k ∈ D.weights →
      Tendsto V l (𝓝 (P.mulVec ((D.project k).mulVec u))) ∧
        ∀ᶠ x in l, V x ∈ step a (normalized D (s x) (F x)) p := by
    by_cases hh : k ∈ D.weights
    swap
    · exact ⟨0,fun h => (hh h).elim⟩
    obtain ⟨t,ht,ht',hu'⟩ := hl.lift p u (hu.symm ▸ hv) k
    obtain ⟨U,hU,hb'⟩ := lift_intersection D p k hL hb (hd k hh) ht ht'
    let Z := fun x => (F x * (B x)⁻¹).mulVec (U x)
    have hZ := weighted_limit D hs hU (hb'.mono fun _ h => h.2) (rapid_transport hL hb he hU)
    rw [hu'] at hZ
    refine ⟨_,fun _ => ⟨tendsto_action (tendsto_const_nhds (x:=P)) hZ,?_⟩⟩
    filter_upwards [hb',hb.eventually (continuous_id.matrix_det.continuousAt.eventually_ne hL)] with x hx hn
    have ht := SplitAnalytic.transport_step a (B x) (F x) hn hx.1
    change P.mulVec ((s x:ℂ)^(-k) • (D.dilation (s x)).mulVec (Z x)) ∈ _
    rw [mulVec_smul,mulVec_mulVec]
    refine (stepSpace a _ p).smul_mem _ ?_
    change _ ∈ step a (P * D.dilation (s x) * F x) p
    rw [step,columnSpace_mul]
    exact ⟨Z x,ht,rfl⟩
  choose U hU using hk
  have hm := tendsto_finsetSum D.weights fun k hk => (hU k hk).1
  rw [←mulVec_sum,D.project_sum,hu] at hm
  refine ⟨_,hm,?_⟩
  filter_upwards [(eventually_all_finset D.weights).mpr (fun k hk => (hU k hk).2)] with x hx
  exact (stepSpace a _ p).sum_mem hx

theorem flag_limit (hs : Tendsto s l atTop) (hL : L.det ≠ 0) (hH : H.det ≠ 0)
    (hb : Tendsto B l (𝓝 L)) (he : Rapid l s (fun x => F x-B x)) (hl : D.LimitFlag a L H)
    (hd : ∀ i k, k ∈ D.weights → ∀ᶠ x in l, D.stepDim a L (a i) k ≤ D.stepDim a (B x) (a i) k) :
    ∃ G : α → Mat r, Tendsto G l (𝓝 H) ∧ ∀ᶠ x in l, (F x).det ≠ 0 ∧ (G x).det ≠ 0 ∧
      ∀ p, step a (normalized D (s x) (F x)) p = step a (G x) p := by
  choose V hV hv using fun j => lift_scaled D hs hL hb he hl (a j) (hd j) (column_mem_step a H j)
  let G : α → Mat r := fun x i j => V j x i
  have hg : Tendsto G l (𝓝 H) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mp (hV j) i
  have hf : Tendsto F l (𝓝 L) := by simpa only [sub_add_cancel,zero_add] using he.tendsto.add hb
  refine ⟨G,hg,?_⟩
  filter_upwards [eventually_all.mpr hv,hs.eventually (eventually_gt_atTop 0),
    hf.eventually (continuous_id.matrix_det.continuousAt.eventually_ne hL),
    hg.eventually (continuous_id.matrix_det.continuousAt.eventually_ne hH)] with x hx hs hf hg
  refine ⟨hf,hg,same_steps ?_ hg hx⟩
  rw [normalized,det_mul,det_mul]
  exact mul_ne_zero (mul_ne_zero (phase_det N Complex.I)
    (det_ne_zero_of_right_inverse (D.dilation_inv _ (Complex.ofReal_ne_zero.mpr hs.ne')))) hf

end
end ZilberPink.Coordinates.BoundaryPositivity
