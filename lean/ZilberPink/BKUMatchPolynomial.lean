import ZilberPink.BKUTransferPolynomial

/-!
# One algebraic equation for every filtered match of two punctured lines
-/

namespace ZilberPink.CurveMatch

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine PlaneVariation Fuchsian
variable {P Q : Finset ℂ} {r s : ℕ} (V : Variation (model P) r) (W : Variation (model Q) s)

theorem support_one (v : Space Q) : CurveSymmetry.supportRank W v 1 = W.data.a (whole (Space Q)) := by
  let B : ModelObj := ⟨Space Q,2,model Q,smooth Q⟩
  have he : sandwich (1 : Mat s) 1 = LinearMap.id := by
    apply LinearMap.ext
    intro M
    change 1*M*1 = M
    rw [one_mul,mul_one]
  rw [CurveSymmetry.supportRank,he,Submodule.map_id]
  exact (W.domain_eq_generic_rank (B:=B) v).symm

/-- Uniform in both marks, the reparametrization and the complex
linear equivalence. No arithmeticity of the punctures, coefficients
or comparison matrix is required. -/
theorem exists_polynomial (y : Space Q) (hs : W.FullMonodromyLie (smooth Q) y)
    (hd : 2 ≤ W.data.a (whole (Space Q))) :
    ∃ q : MvPolynomial (Fin 2) ℂ, q ≠ 0 ∧
      ∀ (u : Space P) (v : Space Q) (g : ℂ → ℂ) (T : Vec r ≃ₗ[ℂ] Vec s),
      AnalyticAt ℂ g (coord v) → g (coord v) = coord u →
      (∀ᶠ t in 𝓝 (coord v), ∀ p : ℤ,
        T '' step V.label (V.H u (line P (g t))) p = step W.label (W.H v (line Q t)) p) →
      MvPolynomial.eval ![coord u,coord v] q = 0 := by
  classical
  obtain ⟨B,Z,hb,_,hz⟩ := W.exists_regular_realization
  obtain ⟨q,hq,he⟩ := exists_transfer_polynomial V W Z hb hz y hs
  have hf := Z.finite_parabolic hb hz hs hd
  let b (z : ℂ) : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 1 - MvPolynomial.C z
  have hb' (z : ℂ) : b z ≠ 0 := by
    intro h
    have h' := congrArg (MvPolynomial.eval ![0,z+1]) h
    simp [b] at h'
  refine ⟨(∏ z ∈ hf.toFinset, b z) * q,
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun z _ => hb' z)
      hq,fun u v g T hg h₀ hh => ?_⟩
  rw [map_mul,mul_eq_zero]
  by_cases hv' : B (coord v) ∈ parabolicSpace W.label 1
  · left
    rw [map_prod]
    exact Finset.prod_eq_zero (hf.mem_toFinset.mpr ⟨coord_notMem v,hv'⟩) (by simp [b])
  right
  let L := LinearMap.toMatrix' T.toLinearMap
  let R := LinearMap.toMatrix' T.symm.toLinearMap
  have hE : L*R = 1 := by
    rw [show L*R = LinearMap.toMatrix' (T.toLinearMap.comp T.symm.toLinearMap) from
      (LinearMap.toMatrix'_comp _ _).symm,
      show T.toLinearMap.comp T.symm.toLinearMap = LinearMap.id from LinearMap.ext fun w => T.apply_symm_apply w,
      LinearMap.toMatrix'_id]
  refine he u v g L R hg h₀ ?_ (by rw [hE,mul_one]) (by rw [hE];exact fun M _ => Commute.one_left M)
    (by rw [hE,support_one];exact hd) ?_
  · have hL : L.mulVec = (T : Vec r → Vec s) := funext fun w => LinearMap.toMatrix'_mulVec _ _
    have hR : R.mulVec = (T.symm : Vec s → Vec r) := funext fun w => LinearMap.toMatrix'_mulVec _ _
    filter_upwards [hh] with t h p
    rw [hL,hR,←h p]
    refine ⟨Subset.rfl,?_⟩
    rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
    rwa [T.symm_apply_apply]
  simpa only [hE,Realization.conjugation,mul_one,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (Z.det v)),
    one_mul] using hv'

end
end ZilberPink.CurveMatch
