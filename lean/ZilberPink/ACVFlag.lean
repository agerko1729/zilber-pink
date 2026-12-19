import ZilberPink.ACVConverge
import ZilberPink.ACVRecovers

/-! # Exact description of the filtration after rescaling -/

namespace ZilberPink.Coordinates.WeightEstimate.Chains

open Filter Matrix HodgeMinors Set
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ} {a : Fin r → ℤ} {N A B : Mat r} (D : Chains N)
  (hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N)

structure LimitFlag (a : Fin r → ℤ) (A B : Mat r) : Prop where
  leading : ∀ k p v, v ∈ step a A p → D.Below k v → (phase N Complex.I).mulVec ((D.project k).mulVec v) ∈ step a B p
  lift : ∀ p u, (phase N Complex.I).mulVec u ∈ step a B p → ∀ k, ∃ v ∈ step a A p,
    D.Below k v ∧ (D.project k).mulVec v = (D.project k).mulVec u

theorem limitFlag {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) {K G : ℕ → Mat r}
    (hk : Tendsto K l (𝓝 (phase N Complex.I))) (hG : Tendsto G l (𝓝 B)) (hd : B.det ≠ 0)
    (he : ∀ᶠ n in l, ∀ p, step a (G n) p = step a (K n * ((D.change hr n).l * A)) p) :
    D.LimitFlag a A B := by
  have hs (C E : Mat r) (p : ℤ) : step a (C*E) p = C.mulVec '' step a E p := columnSpace_mul ..
  constructor
  · intro k p v hv h
    refine columns_limit hd hG (tendsto_action hk ((D.leading_limit hr h).mono_left hl)) ?_
    filter_upwards [he] with n hn
    change (K n).mulVec _ ∈ step a (G n) p
    rw [hn p,hs]
    refine mem_image_of_mem _ ((stepSpace a ((D.change hr n).l * A) p).smul_mem _ ?_)
    change (D.change hr n).l.mulVec v ∈ step a ((D.change hr n).l * A) p
    rw [hs]
    exact mem_image_of_mem _ hv
  intro p u hu k
  obtain ⟨v,hv,he'⟩ := hu
  let U := fun n => (K n)⁻¹.mulVec ((G n).mulVec v)
  have hU : Tendsto U l (𝓝 u) := by
    have hh := tendsto_action (tendsto_inverse (phase_det N Complex.I) hk) (tendsto_action hG (tendsto_const_nhds (x := v)))
    rw [he',mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (phase_det N Complex.I)),one_mulVec] at hh
    exact hh
  refine D.recovers hr hl hU (stepSpace a A p) ?_ k
  have hd' := hk.eventually (continuous_id.matrix_det.continuousAt.eventually_ne (phase_det N Complex.I))
  filter_upwards [he,hd'] with n hn hd'
  have hb : (G n).mulVec v ∈ step a (G n) p := ⟨v,hv,rfl⟩
  rw [hn p,hs,hs] at hb
  obtain ⟨_,⟨t,ht,rfl⟩,h⟩ := hb
  have hj : (K n)⁻¹ * K n = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd')
  change (D.change hr n).v.mulVec ((K n)⁻¹.mulVec ((G n).mulVec v)) ∈ step a A p
  rw [← h,mulVec_mulVec _ (K n)⁻¹,hj,one_mulVec,mulVec_mulVec,(D.change hr n).vl,one_mulVec]
  exact ht

end ZilberPink.Coordinates.WeightEstimate.Chains
