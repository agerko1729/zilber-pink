import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import ZilberPink.GermAnalytic

/-!
# Isolating a fiber on a local parametrization

On the parameter space, add one coordinate for each dimension
of the kernel of the differential. On the subvariety, read
these coordinates using the analytic parameter recovery map.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Module Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n d k : ℕ} {M : ProjectiveModel X n} {x : X}

private theorem exists_isolating_projection {f : Vec d → Vec k} (hf : AnalyticAt ℂ f 0) :
    ∃ (l : ℕ) (P : Vec d →L[ℂ] Vec l), l + finrank ℂ (fderiv ℂ f 0).toLinearMap.range = d ∧
      ∀ᶠ t in 𝓝 0, f t = f 0 → P t = P 0 → t = 0 := by
  let D := fderiv ℂ f 0
  let K := D.toLinearMap.ker
  let e := (finBasis ℂ K).equivFun
  let P := LinearMap.toContinuousLinearMap (e.toLinearMap.comp K.subtype.leftInverse)
  refine ⟨finrank ℂ K, P, ?_, ?_⟩
  · rw [add_comm, D.toLinearMap.finrank_range_add_finrank_ker]
    simp only [Vec, finrank_pi, Fintype.card_fin]
  let T := D.prod P
  have hi : T.toLinearMap.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have hk : v ∈ K := congrArg Prod.fst hv
    have hp : e (K.subtype.leftInverse v) = 0 := congrArg Prod.snd hv
    have he : K.subtype.leftInverse v = ⟨v, hk⟩ :=
      LinearMap.leftInverse_apply_of_inj K.ker_subtype ⟨v, hk⟩
    rw [he] at hp
    exact congrArg Subtype.val (e.map_eq_zero_iff.mp hp)
  let L := LinearMap.toContinuousLinearMap T.toLinearMap.leftInverse
  let J := fun t => L (f t, P t)
  have he : L.comp T = (ContinuousLinearEquiv.refl ℂ (Vec d)).toContinuousLinearMap :=
    ContinuousLinearMap.ext fun v => LinearMap.leftInverse_apply_of_inj hi v
  have hj : HasStrictFDerivAt J (ContinuousLinearEquiv.refl ℂ (Vec d)).toContinuousLinearMap 0 := by
    rw [← he]
    exact L.hasStrictFDerivAt.comp 0 (hf.hasStrictFDerivAt.prodMk P.hasStrictFDerivAt)
  filter_upwards [hj.eventually_left_inverse] with t ht hft hpt
  have ht' : J t = J 0 := congrArg L (Prod.ext hft hpt)
  rw [ht', hj.localInverse_apply_image] at ht
  exact ht.symm

/-- Extra analytic coordinates isolating the central fiber on the
relative germ. Only recovery of nearby points is required. -/
theorem LocalPlot.exists_isolating_coordinates {Z : Subvariety X}
    (A : M.LocalPlot (Z : Set X) x d) {F : X → Vec k} (hf : M.GermAnalytic F x) :
    ∃ (l : ℕ) (Q : X → Vec l), l + finrank ℂ (fderiv ℂ (F ∘ A.g) 0).toLinearMap.range = d ∧
      M.GermAnalytic Q x ∧
      M.Near x (fun y => y ∈ (Z : Set X) → F y = F x → Q y = Q x → y = x) := by
  obtain ⟨l, P, hl, hp⟩ := exists_isolating_projection ((A.center.symm ▸ hf).plot A.plot)
  let q := A.q ∘ M.chart A.j
  have hq : M.GermAnalytic q x := A.germAnalytic_parameters
  have hq₀ : q x = 0 := A.origin
  refine ⟨l, P ∘ q, hl, hq.comp (P.analyticAt _), ?_⟩
  have ht : Tendsto (q ∘ M.value) (𝓝 (M.point x)) (𝓝 0) := by
    simpa only [Function.comp_apply, value_point, hq₀] using hq.continuousAt.tendsto
  have hn := (M.eventually_point_iff x _).mp (ht.eventually hp)
  refine (hn.and A.recovers).mono fun y hy hyZ hyF hyQ => ?_
  have hr : A.g (q y) = y := (hy.2 hyZ).2
  have he : q y = 0 := hy.1 (by simpa only [Function.comp_apply, value_point, hr, A.center] using hyF)
    (by simpa only [Function.comp_apply, value_point, hq₀] using hyQ)
  rw [he, A.center] at hr
  exact hr.symm

end ZilberPink.Coordinates.ProjectiveModel
