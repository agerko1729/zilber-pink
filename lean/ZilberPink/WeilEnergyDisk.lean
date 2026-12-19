import ZilberPink.WeilEnergyMetric
import ZilberPink.WeilDiskSpeed

/-!
# Disk bounds in the base coordinate

A disk through a given point lifts from any marked fiber point. The
speed of its projection rescales the two real coordinate directions.
-/

namespace ZilberPink.Coordinates.Variation

open Matrix Energy Hermitian PathCover Filter Set Function
open scoped Matrix.Norms.Elementwise Topology ComplexOrder

noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {x : X}

open Metric

variable {G Ω : Type*} [Group G] [TopologicalSpace Ω] {Z : FlatCover G Ω}

omit [Group G] in
private theorem lift_unit_disk (q : Ω) {T : ℂ → ℂ} (h₀ : T 0 = Z.z q)
    (hm : MapsTo T (ball 0 1) Z.base) (hd : DifferentiableOn ℂ T (ball 0 1)) :
    ∃ L : ℂ → Ω, L 0 = q ∧ ContinuousOn L (ball 0 1) ∧ EqOn (Z.z ∘ L) T (ball 0 1) := by
  classical
  let O := ball (0:ℂ) 1
  have hb : (0:ℂ) ∈ O := mem_ball_self zero_lt_one
  letI : ContractibleSpace O := (convex_ball _ _).contractibleSpace ⟨0,hb⟩
  letI : LocPathConnectedSpace O := isOpen_ball.locPathConnectedSpace
  let F : C(O,Z.base) := ⟨fun t => ⟨T t,hm t.2⟩,(continuousOn_iff_continuous_restrict.mp hd.continuousOn).subtype_mk _⟩
  obtain ⟨K,hK,hK'⟩ := (Z.cover.existsUnique_continuousMap_lifts F ⟨0,hb⟩ q (Subtype.ext h₀.symm)).exists
  let L := fun t => if h : t ∈ O then K ⟨t,h⟩ else q
  have he (t : ℂ) (ht : t ∈ O) : L t = K ⟨t,ht⟩ := dif_pos ht
  refine ⟨L,(he _ hb).trans hK,?_,?_⟩
  · change ContinuousOn L O
    rw [continuousOn_iff_continuous_restrict,show O.restrict L = K from funext fun t => he t t.2]
    exact K.continuous
  intro t ht
  rw [Function.comp_apply,he _ ht]
  exact congrArg Subtype.val (congrFun hK' ⟨t,ht⟩)

theorem bound_weilMetric_disk (A : WeilMarking Z M x) {C : ℝ}
    (hC : ∀ (H : ℂ → Mat r), DiskMetric.OnDisk V.weight V.label (V.Q x) H (1/2) → ∀ u : ℂ,
      cartanSq (weilForm V.weight V.label (V.Q x) (H 0))
        (fderiv ℝ (fun z => weilForm V.weight V.label (V.Q x) (H z)) 0 u) ≤ C*‖u‖^2)
    {T : ℂ → ℂ} (hm : MapsTo T (ball 0 1) Z.base) (hd : DifferentiableOn ℂ T (ball 0 1))
    (hn : deriv T 0 ≠ 0) :
    (V.weilMetric A).baseDensity (T 0) ≤ 2*C*‖deriv T 0‖⁻¹^2 := by
  have hb : (0:ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  obtain ⟨q,hq⟩ := Z.onto ⟨T 0,hm hb⟩
  have h₀ : T 0 = Z.z q := (congrArg Subtype.val hq).symm
  obtain ⟨L,hl,hc,he⟩ := lift_unit_disk q h₀ hm hd
  let B := V.weilFrame ∘ A.lift ∘ L
  let K := V.weilMetric A
  have hh : DiskMetric.OnDisk V.weight V.label (V.Q x) B (1/2) := by
    intro z hz
    have ht : z ∈ ball 0 1 := mem_ball_zero_iff.mpr (by linarith only [hz])
    filter_upwards [isOpen_ball.mem_nhds ht] with y hy
    have he' : T =ᶠ[𝓝 y] Z.z ∘ L := (isOpen_ball.eventually_mem hy).mono fun _ ht => (he ht).symm
    exact V.horizontal_weilLift A L y (hc.continuousAt (isOpen_ball.mem_nhds hy))
      ((hd.analyticAt (isOpen_ball.mem_nhds hy)).congr he')
  have ht : Tendsto L (𝓝 0) (𝓝 q) := by simpa only [hl] using (hc.continuousAt (isOpen_ball.mem_nhds hb)).tendsto
  have hg : (fun z => weilForm V.weight V.label (V.Q x) (B z)) =ᶠ[𝓝 0] K.localForm q ∘ T := by
    filter_upwards [ht.eventually (K.agrees q),isOpen_ball.mem_nhds hb] with z hz hz'
    exact hz.trans (congrArg (K.localForm q) (he hz'))
  have hd' := (hd.differentiableAt (isOpen_ball.mem_nhds hb)).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hk : DifferentiableAt ℝ (K.localForm q) (T 0) := h₀.symm ▸ (K.smooth q).differentiableAt one_ne_zero
  have hu (u : ℂ) (hv : ‖u‖ = 1) :
      cartanSq (K.localForm q (T 0)) (fderiv ℝ (K.localForm q) (T 0) u) ≤ C*‖deriv T 0‖⁻¹^2 := by
    have hp := hC B hh (u / deriv T 0)
    have hc' (v : ℂ) : fderiv ℝ (K.localForm q ∘ T) 0 v = fderiv ℝ (K.localForm q) (T 0) (v * deriv T 0) :=
      DFunLike.congr_fun (hk.hasFDerivAt.comp 0 hd').fderiv v
    rw [hg.eq_of_nhds,hg.fderiv_eq,hc',norm_div,hv,one_div] at hp
    change cartanSq (K.localForm q (T 0))
      (fderiv ℝ (K.localForm q) (T 0) (u / deriv T 0 * deriv T 0)) ≤ _ at hp
    rwa [div_mul_cancel₀ _ hn] at hp
  rw [h₀,K.baseDensity_eq,← h₀,density]
  linarith only [hu 1 norm_one,hu Complex.I Complex.norm_I]

end
end ZilberPink.Coordinates.Variation
