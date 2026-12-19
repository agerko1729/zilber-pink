import ZilberPink.ACIDeck
import ZilberPink.ACIHeight
import ZilberPink.ACBDomain

/-!
# Metric distortion of peripheral powers

Arbitrarily long finite runs of powers have
bounded distortion for a splitting above each
period sufficiently close to the puncture.
-/

namespace ZilberPink.Coordinates.Variation

open Filter PuncturedLine DiskMetric Energy.Hermitian Energy.Hermitian.EndCover
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    (V : Variation M d) {x : X} {Γ : Subgroup (RationalChange d)}
    (hΓ : V.monodromyGroup x ≤ Γ) {p : ℂ} {r R : ℝ} {f : ℂ → X}

theorem eventually_metric_run (hf : ∀ t ∈ finiteEnd p R, M.HolomorphicCurveAt f t)
    (hr : 0 < r) (hr' : r < R) (γ : Path (M.point (f (around p r 0))) (M.point x)) (N : ℕ) :
    let T := V.transportChange ((γ.symm.trans (ProjectiveModel.holomorphicTurn hf hr hr')).trans γ)
    ∀ᶠ t in 𝓝[≠] p, ∃ H : Mat d, ∃ hH : Polarized V.weight V.label (V.Q x) H,
      PolarizedQuotient.mk Γ ⟨H,hH.mem_polarizedFrames⟩ = V.polarizedPeriodMap hΓ (M.point (f t)) ∧
      ∀ m ≤ N, ∀ v, star v = v →
        sq V.weight V.label (V.Q x) H ((T^m).l.mulVec v) ≤ 5/4 * sq V.weight V.label (V.Q x) H v := by
  let T := V.transportChange ((γ.symm.trans (ProjectiveModel.holomorphicTurn hf hr hr')).trans γ)
  have hT : T ∈ V.monodromyGroup x := ⟨_,rfl⟩
  obtain ⟨k,A,hk,hA⟩ := V.exists_halfplane_marking hf hr hr' γ
  let g := f ∘ param p r k
  let H := V.flatFrame g A
  have ha : ∀ z ∈ upper, HorizontalAt V.weight V.label (V.Q x) H z :=
    fun z hz => V.horizontalAt_of_flatAt (hA z hz).2.1 (hA z hz).1
  obtain ⟨b,hb,hbd⟩ := exists_height V.weight V.label (stride k) N
  filter_upwards [eventually_high_parameter p hr hk b] with t ht
  obtain ⟨z,hz,rfl⟩ := ht
  have hu : z ∈ upper := hb.trans hz
  have hp := (ha z hu).1
  refine ⟨H z,hp,?_,fun m hm v hv => ?_⟩
  · obtain ⟨δ,hδ⟩ := (hA z hu).2.1.1
    apply PolarizedQuotient.forget_injective Γ
    rw [V.forget_polarizedPeriodMap,M.value_point]
    change flagClass V.label Γ ⟨H z,hp.basis⟩ = V.chosenPeriodMap hΓ (g z)
    rw [V.chosenPeriodMap_eq_class hΓ δ]
    apply congrArg
    apply Subtype.ext
    exact congrArg (fun e : RationalChange d => e.l * V.H (g z) (g z)) hδ.symm
  let y := z + ((m*stride k : ℝ) : ℂ)
  have hy : y ∈ upper := shift_upper hu _
  have hg : g y = g z := congrArg f (parameter_period p hk z m)
  have he : (T^m).l * H y = H z := by
    have he : A y = (T^m)⁻¹ * A z := (hA z hu).2.2 m
    unfold H flatFrame
    rw [hg,he,← mul_assoc,← RationalChange.mul_l,mul_inv_cancel_left]
  obtain ⟨δ,hδ⟩ := (V.monodromyGroup x).pow_mem hT m
  have hc : T^m ∈ integralFlagTransports V.label (V.Q x) (V.Q x) (H y) (H z) := by
    refine ⟨hδ ▸ V.transportChange_integral δ,hδ ▸ V.transportChange_isometry δ,?_⟩
    intro q
    rw [← he]
    exact (columnSpace_mul ..).symm
  exact (quadratic_weilForm_transport (ha y hy).1 hp hc v).le.trans (hbd _ _ ha z hz m hm v hv)

end ZilberPink.Coordinates.Variation
