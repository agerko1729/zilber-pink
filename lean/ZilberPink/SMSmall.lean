import ZilberPink.SMChosen
import ZilberPink.SMFixedSlice
import ZilberPink.MOSmall

/-!
# Regular image germs with small residual orbit dimension

A constant subsystem of the endomorphism variation contributes
its full orbit dimension to the codimension of the differential
kernel. The bound applies at special points as well.
-/

namespace ZilberPink.Coordinates.Variation.Subsystem

open EndHodge Set Filter Module ComplexGerms
open scoped Matrix.Norms.Elementwise Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r s : ℕ} {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    {E : IntegralEmbedding (r*r) s} (D : (V.based hs z).endomorphisms.Subsystem E)
    {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral) (hN : ∀ e ∈ Γ, MapsTo e.act (V.genericGroup z) (V.genericGroup z))
    (hE : ∀ e ∈ Γ, MapsTo (action e.l).mulVec E.space E.space)
    (hp : D.variation.data.p (whole X) = 0)

include hQ hI hN hE hp in
theorem exists_residual_equations (x : X) :
    ∃ (m : ℕ) (g : Mat r → Vec m), AnalyticAt ℂ g 1 ∧
      (finrank ℂ (fderiv ℂ g 1).ker : ℤ) ≤ V.data.a (whole X) - D.variation.data.a (whole X) ∧
      ∀ᶠ R in 𝓝 1, R ∈ flagSlice V.label (V.chosenImage hΓ (whole X)) ((V.based hs z).H x x) → g R = 0 := by
  let B := (V.based hs z).H x x
  let C := D.H x x
  have hi := (V.based hs z).covers x
  have hB := V.based_polarized hs z x
  have hC := D.basis _ _ hi
  have he : E.Compatible (EndHodge.label V.label) (action B) D.label C := D.compatible _ _ hi
  have hb := EndHodge.polarized hB
  have hc := E.polarized hb hC he
  obtain ⟨P,hP,hq⟩ := E.exists_projection hb hC he
  have ha : WeightZeroMap P.sectionMap D.label C (EndHodge.label V.label) (action B) := by
    rw [hP]
    exact he
  have hpc := MTQuotient.compatible_of_adjoint hb hc he hq
  have hG := V.rational_genericGroup hs z
  have ht : hodgeTorus V.weight V.label B ⊆ V.genericGroup z :=
    (torus_le_pointGroup _ _ _).trans (V.based_markedGroup hs z x)
  obtain ⟨m,g,hg,hk,hg'⟩ := exists_subsystem_equations hG hB.basis hC hpc ha ht
  have hf : D.variation.pointOrbitRank x = D.variation.data.a (whole X) := by
    letI := M.t1
    rw [← D.variation.domain_point]
    exact D.variation.domain_eq_smooth hs (le_whole _) (D.variation.group_eq_of_period_zero_smooth hs hp (le_whole _))
  refine ⟨m,g,hg, hk.trans (sub_le_sub (V.based_group_rank_le hs z x) hf.ge), ?_⟩
  have hu := isUnit_iff_ne_zero.mpr hB.basis
  let J := LinearMap.toContinuousLinearMap (sandwich B B⁻¹)
  have hJ : J 1 = 1 := by change B * 1 * B⁻¹ = 1; rw [mul_one, B.mul_nonsing_inv hu]
  have hj : Tendsto J (𝓝 1) (𝓝 1) := by simpa only [hJ] using J.continuous.tendsto 1
  filter_upwards [hj.eventually (eventually_projected_parabolic hB.basis hc ha)] with R hR h
  obtain ⟨hd,hl,hs'⟩ := h
  obtain ⟨H,F,hH,hT,hstep,hF,hcomp,htr⟩ := D.exists_fixed_splitting hΓ hQ hI hN hE hp x hs'
  have hm : B * R * B⁻¹ ∈ V.genericGroup z := by
    have hv := isUnit_iff_ne_zero.mpr hd
    have hi := hG.lower_gauge_mem_of_torus hB ht (R.isUnit_nonsing_inv_det hv).ne_zero
      (LowerGauge.inv_lower hd hl) hH hT (by rwa [R.nonsing_inv_nonsing_inv hv])
    have h := hG.inv_mem hi
    rwa [Matrix.mul_inv_rev, Matrix.mul_inv_rev, B.nonsing_inv_nonsing_inv hu,
      R.nonsing_inv_nonsing_inv hv, ← mul_assoc] at h
  have hJ' : J R * B = B * R := Matrix.nonsing_inv_mul_cancel_right _ _ hu
  have hF' := E.polarized (EndHodge.polarized hH) hF hcomp
  exact hg' R hl hm (hR (hG.det_ne hm) H F hH.basis (by rwa [hJ']) hF'
    (MTQuotient.compatible_of_adjoint (EndHodge.polarized hH) hF' hcomp hq) htr)

include hQ hI hN hE hp in
theorem regularAt_residual_curve (ha : V.data.a (whole X) - D.variation.data.a (whole X) ≤ 1)
    (hv : 0 < V.data.p (whole X)) {C : Mat r} (hC : C ∈ V.chosenImage hΓ (whole X)) :
    RegularAt (flagSlice V.label (V.chosenImage hΓ (whole X)) C) 1 1 := by
  obtain ⟨T, ⟨x,hx,hx'⟩,rfl⟩ := hC
  let B : InvertibleFrame r := ⟨(V.based hs z).H x x, (V.based_polarized hs z x).basis⟩
  have he : V.chosenPeriodMap hΓ x = flagClass V.label Γ B := V.chosenPeriodMap_eq_based hs hΓ x
  have hb : B.val ∈ V.chosenImage hΓ (whole X) := ⟨B, ⟨x,hx,he⟩,rfl⟩
  apply (V.biholomorphicAt_flagSlice hΓ (whole X) B.property T.property (he.symm.trans hx')).regularAt
  obtain ⟨m,g,hg,hk,he⟩ := D.exists_residual_equations hΓ hQ hI hN hE hp x
  obtain ⟨_,f,hf,h₀,hm,hn⟩ := V.exists_varying_slice_at hΓ hs hv hb
  have h₁ : g 1 = 0 := he.self_of_nhds (h₀ ▸ hm.self_of_nhds)
  have hl : finrank ℂ (fderiv ℂ g 1).ker ≤ 1 := by exact_mod_cast hk.trans ha
  exact regularAt_one hg (he.mono fun _ h h' => (h h').trans h₁.symm) hl hf h₀ hm hn

include hQ hI hN hE hp in
theorem hodgeSingular_preimage_empty_of_increment (ha : V.data.a (whole X) - D.variation.data.a (whole X) ≤ 1) :
    V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ = ∅ := by
  rw [V.hodgeSingular_eq hΓ hQ hN hs]
  apply V.periodSingular_preimage_empty_of_slices hΓ hQ hI
  intro C hC
  by_cases hv : V.data.p (whole X) = 0
  · exact ⟨0, Nat.zero_le _, V.regularAt_slice_period_zero hΓ hQ hI hs hv hC⟩
  have hn : 0 ≤ V.data.p (whole X) := Int.natCast_nonneg _
  exact ⟨1, le_rfl, D.regularAt_residual_curve hΓ hQ hI hN hE hp ha (by omega) hC⟩

end ZilberPink.Coordinates.Variation.Subsystem
