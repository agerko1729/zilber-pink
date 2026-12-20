import ZilberPink.SpectrumCoverTransfer
import ZilberPink.MotionRestrictionUniversal
import ZilberPink.BelyiLine

/-!
# Transfer of the ordinary test through a polynomial with deleted critical values
-/

namespace ZilberPink.ScottMotion

open Set Function Coordinates PathCover Fuchsian AffineLine
open Fuchsian.Infinitesimal.Equations.Filtered
noncomputable section

variable {P Q : Finset ℂ}

namespace OmissionTest

private theorem finite_fiber {p : Polynomial ℂ} (hd : 0 < p.natDegree) (y : ℂ) :
    (p.eval ⁻¹' {y}).Finite := by
  have hn : p ≠ Polynomial.C y := fun he => by rw [he,Polynomial.natDegree_C] at hd;omega
  rw [Polynomial.preimage_eval_singleton hn]
  exact Polynomial.rootSet_finite _ _

theorem of_polynomial (h : OmissionTest Q) (p : Polynomial ℂ) (hd : 0 < p.natDegree)
    (hp : ∀ z ∈ P, p.eval z ∈ Q) (hc : ∀ z, p.derivative.eval z = 0 → p.eval z ∈ Q) :
    OmissionTest P := by
  have ht : (p.eval ⁻¹' (Q : Set ℂ)).Finite := by
    apply (Q.finite_toSet.biUnion fun z _ => finite_fiber hd z).subset
    exact fun t h => mem_iUnion₂.mpr ⟨p.eval t,h,rfl⟩
  let T := ht.toFinset
  have hm (z : ℂ) : z ∈ T ↔ p.eval z ∈ Q := ht.mem_toFinset
  let e : LineSubstitution T Q := ⟨p,1,by simp,fun t h => by simpa using (hm t).not.mp h⟩
  have he (x : Space T) : coord (e.onModel x) = p.eval (coord x) := by
    simp [e,LineSubstitution.onModel,LineSubstitution.value]
  have hf (y : Space Q) : (e.onModel ⁻¹' {y}).Finite := by
    apply ((finite_fiber hd (coord y)).preimage coord_injective.injOn).subset
    exact fun t h => (he t).symm.trans (congrArg coord h)
  have hu : IsCoveringMapOn p.eval (Q : Set ℂ)ᶜ := by
    apply p.isCoveringMapOn_eval.mono
    rintro _ h ⟨z,hz,rfl⟩
    exact h (hc z hz)
  have hT : (T : Set ℂ)ᶜ = p.eval ⁻¹' (Q : Set ℂ)ᶜ := by rw [ht.coe_toFinset,preimage_compl]
  let G := (classicalLine T).symm.trans (Homeomorph.setCongr hT)
  have hh := (hu.isCoveringMap_restrictPreimage.comp_homeomorph G).homeomorph_comp (classicalLine Q)
  have hw : IsCoveringMap e.regular.onPoints := by
    convert hh using 1
    funext x
    exact congrArg (model Q).point (coord_injective (he ((model T).value x)))
  exact ((omissionTest_iff_cover e.regular hw hf).mpr h).restrict (fun z hz => (hm _).mpr (hp _ hz))

theorem of_pass (h : OmissionTest Q) {p : Polynomial ℚ} (hp : Belyi.Pass p (P : Set ℂ) (Q : Set ℂ)) :
    OmissionTest P := by
  refine h.of_polynomial (Belyi.lifted p) (by simpa [Belyi.lifted] using hp.1) ?_ ?_
  · intro z hz
    rw [Belyi.lifted_eval];exact hp.mem (Or.inl hz)
  intro z hz
  rw [Belyi.lifted_deriv] at hz
  rw [Belyi.lifted_eval];exact hp.mem (Or.inr hz)

end OmissionTest
end
end ZilberPink.ScottMotion
