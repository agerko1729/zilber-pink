import ZilberPink.DirichletIterationSign
import ZilberPink.DirichletIterationMotion
import ZilberPink.DirichletIterationReciprocal

/-!
# The weak reciprocal inequality for the whole-energy infimum

The surface is a finitely punctured plane. The representation is
fixed on the covering as the punctures move. Neither existence nor
smooth dependence of harmonic representatives is assumed.
-/

namespace ZilberPink.Energy.Dirichlet.Deformation

open Filter Set Function Cut Hermitian MeasureTheory Weighted
open scoped Topology ContDiff
noncomputable section

variable {F Ω : Type} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} {U : Set ℂ} (B : Deformation U)
    {P : Finset ℂ} (hp : X.base = (P : Set ℂ)ᶜ) (ho : IsOpen U) (hi : (wholeValues X ρ).Nonempty)

include hp ho hi in
theorem wholeEnergy_distribution : Distribution U (fun t => wholeEnergy (B.covers X t) ρ) := by
  obtain ⟨z,hz⟩ := P.finite_toSet.exists_notMem
  obtain ⟨p,_⟩ := X.onto ⟨z,by rw [hp]; exact hz⟩
  letI : Nonempty Ω := ⟨p⟩
  have hl := B.wholeEnergy_locallyLipschitz ho hi
  obtain ⟨_,L,hL,_⟩ := hi
  refine Distribution.of_scaled (show (0:ℝ) < 16 by norm_num) ?_
  exact B.variation_distribution hp hL ho (continuousOn_const.mul hl.continuousOn) (fun _ _ => rfl)

include hp ho hi in
theorem wholeEnergy_reciprocal_sign (hpos : 0 < wholeEnergy X ρ)
    {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (ht : tsupport f ⊆ U) (hn : ∀ t, 0 ≤ f t) :
    (∫ t, fderiv ℝ f t (gradient (fun s => -1 / wholeEnergy (B.covers X s) ρ) t)) ≤ 0 := by
  refine (B.wholeEnergy_distribution hp ho hi).reciprocal_sign ho
    (B.wholeEnergy_locallyLipschitz ho hi) ?_ hf hc ht hn
  intro t _
  exact ((B.marking X t).log_compare (by norm_num) (B.forward_two t) hi hpos).1

end
end ZilberPink.Energy.Dirichlet.Deformation
