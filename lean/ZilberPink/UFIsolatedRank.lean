import ZilberPink.UFCompactChart
import ZilberPink.UFSubvarietyModel
import ZilberPink.IsolatedRank
import ZilberPink.ZariskiDensity

/-!
# Rank at a nearby regular point of an isolated fiber

On an entire subvariety we can use compact affine chart neighborhoods
even when the ambient model is singular. At an interior maximum
away from the exceptional locus the Levi estimate gives an injective
joint differential.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter Module
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n k l : ℕ} {M : ProjectiveModel X n}
    {Y : Subvariety X} {x : X} {F : X → Vec k} {Q : X → Vec l}

/-- An isolated joint fiber bounds the dimension by the nearby rank
of the first map plus the number of coordinates of the second map. -/
theorem exists_full_rank_on (hx : x ∈ (Y : Set X)) (hf : M.GermAnalytic F x) (hq : M.GermAnalytic Q x)
    (hi : M.Near x (fun y => y ∈ (Y : Set X) → F y = F x → Q y = Q x → y = x))
    {P : X → Prop} (hn : M.Near x P) :
    ∃ (y : X) (B : M.ImmersedPlot Y y (Order.height Y).toNat),
      P y ∧ (Order.height Y).toNat ≤ finrank ℂ (fderiv ℂ (F ∘ B.g) 0).toLinearMap.range + l := by
  let L := (finBasis ℂ (Vec k × Vec l)).equivFun.toContinuousLinearEquiv
  let R := fun y => L ((F y, Q y) - (F x, Q x))
  let f := sqLength ∘ R ∘ M.value
  have hcont (y : X) (hfy : M.GermAnalytic F y) (hqy : M.GermAnalytic Q y) :
      ContinuousAt f (M.point y) :=
    continuous_sqLength.continuousAt.comp (L.continuous.continuousAt.comp
      ((hfy.continuousAt.prodMk hqy.continuousAt).sub continuousAt_const))
  have hf₀ : f (M.point x) = 0 := by
    simp only [f, R, Function.comp_apply, value_point, sub_self, map_zero, sqLength_zero]
  obtain ⟨j, hj, _⟩ := show M.GermAnalytic F x from hf
  have hnear := ((M.isOpen_points_iff _).mp (M.isOpen_points_chart j) x hj).and
    (hf.near.and (hq.near.and (hi.and hn)))
  have hN := (M.eventually_point_iff x (fun z => M.rep (M.value z) j ≠ 0 ∧
    M.GermAnalytic F (M.value z) ∧ M.GermAnalytic Q (M.value z) ∧
    (M.value z ∈ (Y : Set X) → F (M.value z) = F x → Q (M.value z) = Q x → M.value z = x) ∧
    P (M.value z))).mpr hnear
  obtain ⟨W, hW, hsub, hK⟩ := M.exists_compact_inter hx hN
  let K := W ∩ M.value ⁻¹' (Y : Set X)
  have hF : ContinuousOn f K := fun u hu =>
    (hcont _ (hsub hu.1).2.1 (hsub hu.1).2.2.1).continuousWithinAt
  have hpos (u : M.Points) (hu : u ∈ K) (hne : u ≠ M.point x) : 0 < f u := by
    apply sqLength_pos
    intro he
    have heq : (F (M.value u), Q (M.value u)) = (F x, Q x) := sub_eq_zero.mp (L.map_eq_zero_iff.mp he)
    exact hne (congrArg M.point ((hsub hu.1).2.2.2.1 hu.2 (congrArg Prod.fst heq) (congrArg Prod.snd heq)))
  obtain ⟨c, hc, hgap⟩ := exists_energy_gap hK isOpen_interior (mem_interior_iff_mem_nhds.mpr hW) hF hpos
  have ht : ∀ᶠ u in 𝓝 (M.point x), f u < c :=
    (hcont x hf hq).eventually_lt continuousAt_const (hf₀.trans_lt hc)
  obtain ⟨E, hE, hne, hreg⟩ := M.generic_immersedPlot_on Y
  have hcl : M.point x ∈ closure (M.value ⁻¹' ((Y : Set X) \ E)) := by rwa [M.closure_diff hE hne]
  obtain ⟨u, ⟨hu, hue⟩, huw, huc⟩ :=
    ((mem_closure_iff_frequently.mp hcl).and_eventually (inter_mem hW ht)).exists
  obtain ⟨g, hg, hGa⟩ := exists_chart_barrier hE (hsub huw).1 hue
  let b := fun v => ‖g (M.value v)‖ * Real.exp (sqLength (M.chart j (M.value v)))
  have hb : ContinuousOn b K := by
    intro v hv
    have hvj := (hsub hv.1).1
    exact ((hGa _ hvj).1.continuousAt.norm.mul (Real.continuous_exp.continuousAt.comp
      (continuous_sqLength.continuousAt.comp (M.continuousAt_chart hvj)))).continuousWithinAt
  have hbu : 0 < b u := mul_pos (norm_pos_iff.mpr hg) (Real.exp_pos _)
  obtain ⟨ε, he, v, hv, hvW, hvb, hmax⟩ := exists_damped_max hK hF hb hgap ⟨huw, hu⟩ huc hbu
  have hgv : g (M.value v) ≠ 0 := by intro hh; simp [b, hh] at hvb
  obtain ⟨hvj, hvf, hvq, _, hvP⟩ := hsub hv.1
  obtain ⟨B⟩ := hreg (M.value v) hv.2 (fun hy => hgv ((hGa _ hvj).2 hy))
  have hm : IsLocalMax (fun t => ‖g (B.g t)‖ *
      Real.exp (sqLength (M.chart j (B.g t)) - ε * sqLength (R (B.g t)))) 0 := by
    have hBt : Tendsto (M.point ∘ B.g) (𝓝 0) (𝓝 v) := by
      simpa only [Function.comp_apply, B.center, point_value] using B.plot.continuousAt_point.tendsto
    filter_upwards [B.lands, hBt.eventually (mem_interior_iff_mem_nhds.mp hvW)] with t ht htw
    have hh := hmax (show M.point (B.g t) ∈ K from ⟨htw, ht⟩)
    simpa only [f, b, Function.comp_apply, value_point, B.center, mul_assoc, ← Real.exp_add, neg_mul,
      sub_eq_add_neg] using hh
  have hD := (B.center.symm ▸ hvf).plot B.plot
  have hC := (B.center.symm ▸ hvq).plot B.plot
  have hR : AnalyticAt ℂ (R ∘ B.g) 0 :=
    (L.toContinuousLinearMap.analyticAt _).comp ((hD.prod hC).sub analyticAt_const)
  have hinj : Function.Injective (fderiv ℂ (R ∘ B.g) 0) :=
    injective_of_leviMax hR (B.plot.analytic_chart (B.center.symm ▸ hvj))
      ((B.center.symm ▸ (hGa _ hvj).1).plot B.plot) (B.injective_chart hvj)
      (by simpa only [Function.comp_apply, B.center] using hgv) he hm
  let D := fderiv ℂ (F ∘ B.g) 0
  let C := fderiv ℂ (Q ∘ B.g) 0
  have hdiff : fderiv ℂ (R ∘ B.g) 0 = L.toContinuousLinearMap.comp (D.prod C) :=
    (L.toContinuousLinearMap.hasFDerivAt.comp 0
      ((hD.differentiableAt.hasFDerivAt.prodMk hC.differentiableAt.hasFDerivAt).sub_const (F x, Q x))).fderiv
  let T := D.toLinearMap.rangeRestrict.prod C.toLinearMap
  have hT : Function.Injective T := by
    intro a b hab
    apply hinj
    rw [hdiff]
    exact congrArg (fun z : D.toLinearMap.range × Vec l => L (z.1.val, z.2)) hab
  refine ⟨M.value v, B, hvP, ?_⟩
  simpa only [finrank_prod, Vec, finrank_pi, Fintype.card_fin] using LinearMap.finrank_le_finrank_of_injective hT

end ZilberPink.Coordinates.ProjectiveModel
