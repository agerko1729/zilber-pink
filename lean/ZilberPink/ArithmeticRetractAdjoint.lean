import ZilberPink.EulerBased
import ZilberPink.LogDegreeGauge
import ZilberPink.LieDescentEquation

/-!
# Endomorphism connections preserve logarithmic ends and arithmeticity
-/

namespace ZilberPink.Fuchsian.Retract

open Matrix Filter Coordinates EndHodge Segre
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {p : ℂ} {A F : ℂ → Mat r}

private def operator (r : ℕ) : Mat r →L[ℂ] Mat (r*r) :=
  ((pairLinear.flip 1 - pairLinear 1) : Mat r →ₗ[ℂ] Mat (r*r)).toContinuousLinearMap

private theorem ad_deriv {B C : Mat r} (h : HasDerivAt F (B * F p - F p * C) p) (hd : (F p).det ≠ 0) :
    HasDerivAt (action ∘ F) (ad B * action (F p) - action (F p) * ad C) p := by
  have hi : HasDerivAt (fun t => (F t)⁻¹) (C * (F p)⁻¹ - (F p)⁻¹ * B) p := by
    apply (inverse_derivative h hd).congr_deriv
    have hu := isUnit_iff_ne_zero.mpr hd
    simp only [neg_mul,mul_sub,sub_mul,mul_assoc,mul_nonsing_inv _ hu,mul_one,nonsing_inv_mul_cancel_left _ _ hu]
    abel
  simp only [ad,action,sub_mul,mul_sub,EndHodge.pair_mul,mul_one,one_mul]
  apply hasDerivAt_mat
  intro i j
  obtain ⟨a,b,rfl⟩ := exists_index i
  obtain ⟨c,d,rfl⟩ := exists_index j
  simp only [Function.comp_apply,action_index,Matrix.sub_apply,pair_index]
  apply ((hasDerivAt_entry h a c).fun_mul (hasDerivAt_entry hi d b)).congr_deriv
  simp only [Matrix.sub_apply]
  ring

private theorem mero_entry (h : MeromorphicAt F p) (i j) : MeromorphicAt (fun t => F t i j) p := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,LogDegree.analytic_entry hn i j⟩

private theorem mero_pair {G : ℂ → Mat r} (h : MeromorphicAt F p) (k : MeromorphicAt G p) :
    MeromorphicAt (fun t => pair (F t) (G t)) p := by
  apply PlaneVariation.meromorphic_entries
  intro i j
  obtain ⟨a,b,rfl⟩ := exists_index i
  obtain ⟨c,d,rfl⟩ := exists_index j
  simp only [pair_index]
  exact (mero_entry h a c).mul (mero_entry k d b)

theorem log_frame (h : LogFrameAt A p) : LogFrameAt (ad ∘ A) p := by
  obtain ⟨C,T,K,hc,hd,he⟩ := h
  have hg : MeromorphicAt (fun z => (action (C z))⁻¹) p := by
    refine (mero_pair hd hc).congr ?_
    filter_upwards [he] with t ht
    rw [← action_inv ht.1,action,nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht.1)]
  obtain ⟨L,hL,hL'⟩ := (operator r).bound
  refine ⟨action ∘ C,ad ∘ T,L * K,mero_pair hc hd,hg,?_⟩
  filter_upwards [he] with t ht
  refine ⟨action_det_ne ht.1,ad_deriv ht.2.1 ht.1,?_⟩
  calc
    _ ≤ ‖t-p‖ * (L * ‖T t‖) := mul_le_mul_of_nonneg_left (hL' _) (norm_nonneg _)
    _ = L * (‖t-p‖ * ‖T t‖) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left ht.2.2 hL.le

theorem ends_ad (h : LogarithmicEnds P A) : LogarithmicEnds P (ad ∘ A) := by
  have he : atInfinity (ad ∘ A) = ad ∘ atInfinity A := funext fun z => ((operator r).map_smul _ _).symm
  exact ⟨fun p hp => log_frame (h.finite p hp),he.symm ▸ log_frame h.infinite⟩

theorem equivariant_ad (h : Equivariant P A) : Equivariant P (ad ∘ A) := by
  intro σ z hz
  change ad (A (σ z)) = (ad (A z)).map σ.toRingHom
  rw [h σ z hz]
  unfold ad
  have hi : (1 : Mat r).map σ.toRingHom = 1 := map_one σ.toRingHom.mapMatrix
  rw [Matrix.map_sub _ σ.toRingHom.map_sub,pair_map,pair_map,hi]
  rfl

end
end ZilberPink.Fuchsian.Retract
