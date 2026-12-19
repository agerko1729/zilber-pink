import ZilberPink.BranchOrbit
import ZilberPink.BranchSymmetric
import ZilberPink.BranchMap

/-! # Holomorphic moments of a list of stabilizer elements -/

namespace ZilberPink.Coordinates.PolarizedQuotient

open Filter Set BranchFrame ComplexGerms.LocalBranch
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r k l c : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} {C : polarizedFrames w a Q} {D : Set (polarizedFrames w a Q)}
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
    (hI : ∀ e ∈ Γ, e.integral) (hD : DomainQuotient.LocallySaturated Γ D)
    {b : Vec l → DomainQuotient Γ D} {H : Vec l → Mat r}
    (J : Fin c ≃ flagStabilizer Γ C)

def orbitList (H : Mat r) := moments (fun i => normalize a C.val (J i).val.l H)

theorem analytic_orbitList : AnalyticAt ℂ (orbitList J) C.val :=
  analytic_moments fun i => analytic_normalize a analyticAt_const analyticAt_const analyticAt_id C.property.1 (J i).val.det_left_ne_zero rfl

include hQ hI in
theorem exists_orbitList :
    ∃ F : PolarizedQuotient w a Q Γ → Vec (count r c), FrameHolomorphic univ (mk Γ C) F ∧
      ∀ᶠ B in 𝓝 C, F (mk Γ B) = orbitList J B.val := by
  letI := Fintype.ofEquiv (Fin c) J
  obtain ⟨R,hR⟩ := exists_representatives_normalize C hQ hI
  let G := fun B => monomial c (C.val⁻¹ * B)
  have hg : AnalyticAt ℂ G C.val := (analytic_monomial c _).comp (HodgeMinors.Relative.analytic_mul analyticAt_const analyticAt_id)
  obtain ⟨F,hF,he⟩ := R.analytic_sum hg
  refine ⟨F,hF,?_⟩
  filter_upwards [R.isOpen.mem_nhds R.mem] with B hB
  rw [he B hB]
  symm
  apply Fintype.sum_equiv J
  intro i
  simp only [G,hR,Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr C.property.1)]

include hQ hI hD in
theorem factor_orbitList (L : DomainQuotient.EmbeddingChart (b 0) k) (hc : mk Γ C = (b 0).val)
    (hb : ContinuousAt b 0) (hH : AnalyticAt ℂ H 0) (h₀ : H 0 = C.val)
    (he : ∀ᶠ t in 𝓝 0, ∃ T, T.val = H t ∧ mk Γ T = (b t).val) :
    ∃ g : Vec k → Vec (count r c), AnalyticAt ℂ g (L.coord (b 0)) ∧
      ∀ᶠ t in 𝓝 0, g (L.coord (b t)) = orbitList J (H t) := by
  obtain ⟨F,hF,hu⟩ := exists_orbitList hQ hI J
  have hf : DomainQuotient.Holomorphic univ (b 0) (F ∘ Subtype.val) := by
    apply (DomainQuotient.holomorphic_iff hQ hD F).mpr
    rw [← hc]
    obtain ⟨B,hB,φ,hφ,h⟩ := hF
    exact ⟨B,hB,φ,hφ,h.mono fun _ h _ => h (mem_univ _)⟩
  obtain ⟨g,hg,hh⟩ := L.factor_vec L.mem hf
  refine ⟨g,hg,?_⟩
  rw [nhds_subtype] at hu
  obtain ⟨U,hU,hu⟩ := mem_comap.mp hu
  rw [← h₀] at hU
  filter_upwards [hb.eventually hh,hH.continuousAt.eventually hU,he] with t ht hU' h
  obtain ⟨T,hT,hb'⟩ := h
  exact ht.trans ((congrArg F hb'.symm).trans ((hu (a := T) (show T.val ∈ U by rw [hT]; exact hU')).trans (congrArg (orbitList J) hT)))

end
end ZilberPink.Coordinates.PolarizedQuotient
