import ZilberPink.ABFGroup
import ZilberPink.PeriodFrame

/-!
# The germ tested by group polynomials

The order of the factors in the discrepancy is the one
in OpenAI, *Effective Zilber–Pink for mixed Shimura varieties*,
in the rank argument. The zero extension off the group has
no effect on the germ at the origin.
-/

namespace ZilberPink.Coordinates.Jets

open Filter Module MvPolynomial
open scoped Topology
noncomputable section

open scoped Matrix.Norms.Frobenius

variable {r k : ℕ} (G : Set (Mat r)) (l : ℕ) (φ : Vec k → Mat r)

open scoped Classical in
def pullback : groupPolynomials G l →ₗ[ℂ] (Vec k → ℂ) :=
  LinearMap.pi fun w => if h : (φ w)⁻¹ * φ 0 ∈ G then
    (LinearMap.proj (⟨(φ w)⁻¹ * φ 0,h⟩ : G)).comp (groupPolynomials G l).subtype else 0

theorem pullback_apply (p : groupPolynomials G l) (w : Vec k) (h : (φ w)⁻¹ * φ 0 ∈ G) :
    pullback G l φ p w = p.val ⟨_,h⟩ := by
  simp only [pullback,LinearMap.pi_apply,dif_pos h,LinearMap.comp_apply,Submodule.subtype_apply,
    LinearMap.proj_apply]

variable {G l φ}

theorem pullback_germ (hG : RationalGroup G) (hφ : ∀ᶠ w in 𝓝 0, φ w ∈ G)
    (p : groupPolynomials G l) :
    ∃ q : MvPolynomial (Fin (r*r)) ℂ, q.totalDegree ≤ l ∧
      pullback G l φ p =ᶠ[𝓝 0] fun w => eval (EndHodge.pack ((φ w)⁻¹ * φ 0)) q := by
  obtain ⟨q,hq,he⟩ := exists_polynomial G p
  refine ⟨q,hq,hφ.mono fun w hw => ?_⟩
  have hh := hG.mul_mem _ (hG.inv_mem hw) _ hφ.self_of_nhds
  exact (pullback_apply G l φ p w hh).trans (he ⟨_,hh⟩).symm

theorem pullback_analytic (hG : RationalGroup G) (hφ : ∀ᶠ w in 𝓝 0, φ w ∈ G)
    (ha : AnalyticAt ℂ φ 0) (p : groupPolynomials G l) : AnalyticAt ℂ (pullback G l φ p) 0 := by
  obtain ⟨q,_,he⟩ := pullback_germ hG hφ p
  let U := (EndHodge.unpackEquiv r).symm.toContinuousLinearEquiv
  have hp : AnalyticAt ℂ (EndHodge.pack ∘ φ) 0 := (U.analyticAt _).comp ha
  have ht (i j : Fin r) : AnalyticAt ℂ (fun t => φ t i j) 0 := by
    simpa only [Function.comp_apply,EndHodge.pack,Equiv.symm_apply_apply] using analyticAt_pi_iff.mp hp (finProdFinEquiv (i,j))
  have hd := hG.det_ne hφ.self_of_nhds
  have hq (i : Fin (r*r)) : AnalyticAt ℂ (fun t => EndHodge.pack ((φ t)⁻¹ * φ 0) i) 0 := by
    obtain ⟨⟨j,l⟩,rfl⟩ := finProdFinEquiv.surjective i
    simp only [EndHodge.pack,Equiv.symm_apply_apply]
    exact analytic_mul_frame (B := fun _ => φ 0) (analytic_inverse_frame ht hd) (fun _ _ => analyticAt_const) j l
  exact (AnalyticAt.aeval_mvPolynomial hq q).congr he.symm

end
end ZilberPink.Coordinates.Jets
