import ZilberPink.DirichletIterationSeed

/-!
# Interpolating between packets at a fixed parameter
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Function Matrix Filter Set Hermitian Cut MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {F Ω : Type} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} {K U : Set ℂ}
    (A B : FlatMetric X ρ) {a : ℝ}

theorem total_congr_value (h : A.value = B.value) (hm : MeasurableSet K) (hk : K ⊆ X.base) :
    A.total K = B.total K :=
  setIntegral_congr_fun hm fun _ hz => density_eq_of_near _ _ (hk hz)
    (.of_forall fun _ p _ => congrFun h p)

def jointMetric (ha : a ∈ Icc 0 1) : FlatMetric X ρ :=
  blended A B (f := fun _ => a) contDiff_const (fun _ => ha)

theorem joint_density (ha : a ∈ Icc 0 1) {z : ℂ} (hz : z ∈ X.base) :
    (jointMetric A B ha).baseDensity z ≤ 2*(A.baseDensity z + B.baseDensity z) := by
  obtain ⟨p,hp⟩ := X.onto ⟨z,hz⟩
  have he : X.z p = z := congrArg Subtype.val hp
  subst z
  rw [FlatMetric.baseDensity_eq,A.baseDensity_eq,B.baseDensity_eq]
  let f := A.localForm p
  let g := B.localForm p
  let h := blendField (fun _ => a) f g
  have hu (v : ℂ) : cartanSq (h (X.z p)) (fderiv ℝ h (X.z p) v) ≤
      2*(cartanSq (f (X.z p)) (fderiv ℝ f (X.z p) v) + cartanSq (g (X.z p)) (fderiv ℝ g (X.z p) v)) := by
    have he := derivativeBlend (local_smooth A p) (local_smooth B p)
      (show ContDiffAt ℝ 1 (fun _ : ℂ => a) (X.z p) from contDiffAt_const) v
    rw [fderiv_const_apply] at he
    change fderiv ℝ h (X.z p) v = blendVel a 0 _ _ _ _ at he
    rw [blendVel,zero_smul,add_zero] at he
    change fderiv ℝ h (X.z p) v = _ at he
    rw [he]
    exact blend_le (A.local_pos p) (B.local_pos p) ha (fderiv ℝ f (X.z p) v) (fderiv ℝ g (X.z p) v)
  calc
    _ ≤ _ := add_le_add (hu 1) (hu Complex.I)
    _ = _ := by unfold Hermitian.density; dsimp only [f,g]; ring

theorem joint_total (ha : a ∈ Icc 0 1) (hc : IsCompact K) (hk : K ⊆ X.base) :
    (jointMetric A B ha).total K ≤ 2*(A.total K+B.total K) := by
  have hi := A.integrableOn hc hk
  have hj := B.integrableOn hc hk
  unfold FlatMetric.total
  rw [← integral_add hi hj,← integral_const_mul]
  exact setIntegral_mono_on ((jointMetric A B ha).integrableOn hc hk) ((hi.add hj).const_mul _)
    hc.isClosed.measurableSet (fun _ hz => joint_density A B ha (hk hz))

namespace Packet

def constant (h : ∀ p, X.z p ∈ K → Smooth (A.localForm p) (X.z p)) : Packet X ρ K where
  metric _ := A
  fixed _ _ _ := rfl
  smooth t S z hz hs := by
    have hp := S.proj z hs
    have he : A.value ∘ S.lift =ᶠ[𝓝 z] A.localForm (S.lift z) := by
      filter_upwards [S.open_region.eventually_mem hs,
        ((S.cont z hs).continuousAt (S.open_region.mem_nhds hs)).eventually (A.agrees (S.lift z))] with y hy hh
      rw [Function.comp_apply,hh,Function.comp_apply,S.proj y hy]
    have hF : Smooth (A.localForm (S.lift z)) z := by
      have ht := h (S.lift z) (hp.symm ▸ hz)
      rwa [hp] at ht
    have hG : MetricGerm (A.value ∘ S.lift) z := .of_smooth
      (((eventually_eventually_nhds.mpr he).and hF).mono fun _ hu => hu.2.congr_of_eventuallyEq hu.1)
      (.of_forall fun _ => A.pos _)
    exact (show MetricGerm _ (Prod.snd (t,z)) from hG).reparam contDiff_snd

variable (P R : Packet X ρ K) {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (h : ∀ t, f t ∈ Icc 0 1)
  (he : AgreesOutside (P.metric 0) (R.metric 0) (interior K))

theorem price_congr (D : Deformation U) (hc : IsCompact K) (hk : K ⊆ X.base) {t : ℂ}
    (ht : (P.metric t).value = (R.metric t).value) : P.price D t = R.price D t :=
  total_congr_value _ _ ht (hc.image (D.e t).continuous).isClosed.measurableSet (image_mono hk)

include he in
theorem joint_fixed (t : ℂ) (p : Ω) (hp : X.z p ∉ interior K) :
    (jointMetric (P.metric t) (R.metric t) (h t)).value p = (R.metric 0).value p := by
  change blend (f t) ((P.metric t).value p) ((R.metric t).value p) = _
  rw [P.fixed _ _ hp,R.fixed _ _ hp,he p hp,blend]
  module

def interpolate : Packet X ρ K where
  metric t := jointMetric (P.metric t) (R.metric t) (h t)
  fixed t p hp := (P.joint_fixed R h he t p hp).trans (P.joint_fixed R h he 0 p hp).symm
  smooth t S z hz hs := by
    refine MetricGerm.of_smooth ?_ (.of_forall fun _ => (jointMetric _ _ _).pos _)
    filter_upwards [(P.smooth t S z hz hs).smooth,(R.smooth t S z hz hs).smooth] with y hy hu
    have ht : ContDiffAt ℝ ∞ (fun p : Point => f p.1) y := (hf.comp contDiff_fst).contDiffAt
    exact (ht.smul hy).add ((contDiffAt_const.sub ht).smul hu)

theorem interpolate_zero {t : ℂ} (ht : f t = 0) :
    ((P.interpolate R hf h he).metric t).value = (R.metric t).value := by
  funext p
  change blend (f t) _ _ = _
  simp [ht,blend]

theorem interpolate_one {t : ℂ} (ht : f t = 1) :
    ((P.interpolate R hf h he).metric t).value = (P.metric t).value := by
  funext p
  change blend (f t) _ _ = _
  simp [ht,blend]

end Packet
end
end ZilberPink.Energy.Dirichlet.Weighted
