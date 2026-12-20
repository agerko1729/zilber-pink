import ZilberPink.PlaneVariationMatrix

/-! A constant logarithmic residue in a meromorphic frame. -/

namespace ZilberPink.Fuchsian

open Filter Coordinates Matrix
open scoped Topology Matrix.Norms.Frobenius

variable {d : ℕ} {p : ℂ} {A C T : ℂ → Mat d} {L : Mat d}

theorem meromorphic_product (hc : MeromorphicAt C p) (ht : MeromorphicAt T p) :
    MeromorphicAt (fun z => C z * T z) p := by
  obtain ⟨n,hn⟩ := hc
  obtain ⟨m,hm⟩ := ht
  refine ⟨m+n,?_⟩
  simpa only [pow_add,smul_mul_assoc,mul_smul_comm,smul_smul] using hn.fun_mul hm

structure ResidueFrame (A : ℂ → Mat d) (p : ℂ) (C : ℂ → Mat d) (L : Mat d) : Prop where
  mero : MeromorphicAt C p
  inv : MeromorphicAt (fun t => (C t)⁻¹) p
  eqn : ∀ᶠ z in 𝓝[≠] p, (C z).det ≠ 0 ∧
    HasDerivAt C (((z-p)⁻¹ • L) * C z - C z * A z) z

theorem ResidueFrame.logFrameAt (h : ResidueFrame A p C L) : LogFrameAt A p := by
  refine ⟨C,fun z => (z-p)⁻¹ • L,‖L‖,h.mero,h.inv,?_⟩
  filter_upwards [h.eqn,self_mem_nhdsWithin] with z he hn
  refine ⟨he.1,he.2,?_⟩
  rw [norm_smul,norm_inv,mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn))]

theorem ResidueFrame.meromorphic (h : ResidueFrame A p C L) : MeromorphicAt A p := by
  have ht : MeromorphicAt (fun z => (z-p)⁻¹ • L) p :=
    (analyticAt_id.sub analyticAt_const).meromorphicAt.inv.smul (MeromorphicAt.const _ _)
  refine (meromorphic_product h.inv ((meromorphic_product ht h.mero).sub h.mero.deriv)).congr ?_
  filter_upwards [h.eqn] with z hz
  change (C z)⁻¹ * (((z-p)⁻¹ • L) * C z - deriv C z) = A z
  have hd : deriv C z = ((z-p)⁻¹ • L) * C z - C z * A z := hz.2.deriv
  rw [hd,sub_sub_cancel,nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hz.1)]

theorem ResidueFrame.powerBoundInfinity (h : ResidueFrame (atInfinity A) 0 C L) : PowerBoundInfinity A := by
  apply powerBoundInfinity_of_inv
  apply powerBoundAt_of_meromorphic
  have ht : AnalyticAt ℂ (fun z : ℂ => -(z^2)) 0 := (analyticAt_id.pow _).neg
  refine (ht.meromorphicAt.smul h.meromorphic).congr ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  change -(z^2) • atInfinity A z = A z⁻¹
  rw [atInfinity,smul_smul,neg_mul_neg,mul_inv_cancel₀ (pow_ne_zero _ hz),one_smul]

end ZilberPink.Fuchsian
