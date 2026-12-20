import ZilberPink.SpinSliceCone
import ZilberPink.AALLine

/-! Choosing a direction for the monic projection transverse to an immersed divisor. -/

namespace ZilberPink.PathCover.SpinSlice

open Coordinates PolynomialOpen AffinePrincipal Separation.Nilpotence Function Filter Set Module
open scoped Topology
noncomputable section

variable {d : ℕ} {p : Poly (d+1)}

-- As in AALDirection, the coefficient of each power is continuous in the direction.
private theorem continuous_along (p : Poly d) : ∀ k, Continuous (fun v : Vec d => (Separation.Nilpotence.along v p).coeff k) := by
  induction p using MvPolynomial.induction_on with
  | C c => intro k; simp only [Separation.Nilpotence.along,MvPolynomial.aeval_C]; exact continuous_const
  | add p q hp hq =>
    intro k
    simp only [map_add,Polynomial.coeff_add]
    exact (hp k).add (hq k)
  | mul_X p i hp =>
    intro k
    have he (v : Vec d) : Separation.Nilpotence.along v (p * MvPolynomial.X i) = (Separation.Nilpotence.along v p * Polynomial.C (v i)) * Polynomial.X := by
      rw [map_mul,show Separation.Nilpotence.along v (MvPolynomial.X i) = _ from MvPolynomial.aeval_X _ _,mul_assoc]
    cases k with
    | zero => simp only [he,Polynomial.coeff_mul_X_zero]; exact continuous_const
    | succ k =>
      simp only [he,Polynomial.coeff_mul_X,Polynomial.coeff_mul_C]
      exact (hp k).mul (continuous_apply i)

theorem transverse_direction (hp : p ≠ 0) (H : Submodule ℂ (Vec (d+1))) (hH : H ≠ ⊤) :
    ∃ v : Vec (d+1), (∀ i, IsAlgebraic ℚ (v i)) ∧ v ∉ H ∧ v 0 ≠ 0 ∧ (Separation.Nilpotence.along v p).coeff p.totalDegree ≠ 0 := by
  obtain ⟨v,hv,hn⟩ := exists_direction hp
  have hh := ((continuous_apply 0).continuousAt.eventually_ne hv).and
    ((continuous_along p p.totalDegree).continuousAt.eventually_ne hn)
  have he : ∃ᶠ u in 𝓝 v, u ∉ H := by
    apply not_eventually.mp
    intro h
    exact hH (H.eq_top_of_nonempty_interior' ⟨v,mem_interior_iff_mem_nhds.mpr h⟩)
  obtain ⟨a,ha,ha'⟩ := (he.and_eventually hh.eventually_nhds).exists
  have hz := (H.closed_of_finiteDimensional.isOpen_compl.eventually_mem ha).and ha'
  obtain ⟨u,hu,ha,_⟩ := mem_closure_iff_nhds.mp (Specialization.algebraic_dense a) _ hz
  exact ⟨u,ha,hu⟩

theorem parallel_open {n : ℕ} {g : Vec n → Vec d} {v : Vec d} (hd : n+1 = d)
    (ha : AnalyticAt ℂ g 0) (hi : Injective (fderiv ℂ g 0))
    (hn : v ∉ (fderiv ℂ g 0).toLinearMap.range) :
    Filter.map (fun z : Vec n × ℂ => g z.1 + z.2 • v) (𝓝 (0,0)) = 𝓝 (g 0) := by
  let A := fderiv ℂ g 0
  let F := ContinuousLinearMap.fst ℂ (Vec n) ℂ
  let S := ContinuousLinearMap.snd ℂ (Vec n) ℂ
  let D := A.comp F + S.smulRight v
  have h : HasStrictFDerivAt (fun z : Vec n × ℂ => g z.1 + z.2 • v) D (0,0) :=
    (ha.hasStrictFDerivAt.comp (0,0) F.hasStrictFDerivAt).add (S.smulRight v).hasStrictFDerivAt
  have hD : Injective D.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨t,u⟩ ht
    change A t + u • v = 0 at ht
    have hu : u = 0 := by
      by_contra hne
      apply hn
      apply (Submodule.smul_mem_iff _ hne).mp
      rw [eq_neg_of_add_eq_zero_right ht]
      exact A.toLinearMap.range.neg_mem ⟨t,rfl⟩
    rw [hu,zero_smul,add_zero] at ht
    have ht' : t = 0 := hi (ht.trans (map_zero A).symm)
    rw [hu,ht'];rfl
  have he : finrank ℂ (Vec n × ℂ) = finrank ℂ (Vec d) := by
    simp only [finrank_prod,finrank_pi,finrank_self,Fintype.card_fin,hd]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hD
  simpa only [zero_smul,add_zero] using h.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hs)

end
end ZilberPink.PathCover.SpinSlice
