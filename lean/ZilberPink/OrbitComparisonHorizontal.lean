import ZilberPink.GenericFiberComparison
import ZilberPink.FiltrationSections

/-!
# A limitation of comparison with full period models

Griffiths transversality prevents such a comparison when
the generic Lie algebra has a direction of degree below minus one.
-/

namespace ZilberPink.Coordinates

open Function Filter Set
open scoped Topology
noncomputable section

namespace Variation

open scoped Matrix.Norms.Frobenius

/-- Full period dimension forces horizontality of the whole generic
orbit. The argument can start at a critical or special fiber. -/
theorem horizontal_of_filling {B : ModelObj} {r : ℕ} (V : Variation B.M r)
    (h : V.data.a (whole B.X) ≤ V.data.p (whole B.X)) (x : B.X) :
    lie (V.genericGroup x) ⊆ endFiltration V.label (V.H x x) (-1) := by
  intro X hX p v hv
  have hG := V.rational_genericGroup B.smooth x
  let U : Vec 1 →L[ℂ] lieSpace hG := (ContinuousLinearMap.proj 0).smulRight ⟨X,hX⟩
  let L := (lieSpace hG).subtypeL.comp U
  let E := fun t => NormedSpace.exp (L t)
  have hE : AnalyticAt ℂ E 0 := (NormedSpace.exp_analytic _).comp (L.analyticAt 0)
  have hd : HasFDerivAt E L 0 := by
    have he : HasFDerivAt NormedSpace.exp (1 : Mat r →L[ℂ] Mat r) (L 0) := by
      rw [map_zero]
      exact hasFDerivAt_exp_zero
    exact he.comp 0 L.hasFDerivAt
  let D := fun t => E t * V.H x x
  have ha : AnalyticAt ℂ D 0 := hE.fun_mul analyticAt_const
  have hm : ∀ᶠ t in 𝓝 0, D t ∈ orbitFrames V.label (realIdentityGroup (V.genericGroup x)) (V.H x x) := by
    have ht : Tendsto U (𝓝 0) (𝓝 0) := by simpa only [map_zero] using U.continuous.tendsto 0
    exact ht.eventually (hG.eventually_exp_real_orbit (V.polarized _ _ (V.covers x)) (V.torus_subset_genericGroup x))
  obtain ⟨e,g,hg,hf⟩ := V.lift_flag_plot x (D:=D)
    (fun i j => ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).analyticAt _).comp ha) hm h
  obtain ⟨F,hF⟩ := V.transversality x 1 g hg (hf.mono fun _ u => u.1)
  let P : Mat r →L[ℂ] Vec r := LinearMap.toContinuousLinearMap
    { toFun := fun T => e.l.mulVec (T.mulVec v)
      map_add' := by intros; rw [Matrix.add_mulVec,Matrix.mulVec_add]
      map_smul' := by intros; rw [Matrix.smul_mulVec,Matrix.mulVec_smul]; rfl }
  have hk : ∀ᶠ t in 𝓝 0, P (E t) ∈ step V.label (V.H x (g t)) p := by
    filter_upwards [hf] with t h'
    rw [←h'.2 p]
    unfold D step
    rw [columnSpace_mul,columnSpace_mul]
    exact mem_image_of_mem _ (mem_image_of_mem _ hv)
  have he' := hF.sections p (P ∘ E) ((P.analyticAt _).comp hE) hk 1
  rw [(P.hasFDerivAt.comp 0 hd).fderiv,ContinuousLinearMap.comp_apply] at he'
  have hL : L 1 = X := one_smul ℂ X
  have hD : D 0 = V.H x x := by simp [D,E]
  change P (L 1) ∈ step V.label (V.H x (g 0)) (p-1) at he'
  rw [hL,←hf.self_of_nhds.2 (p-1),hD] at he'
  unfold step at he'
  rw [columnSpace_mul] at he'
  obtain ⟨u,hu,h'u⟩ := he'
  change e.l.mulVec u = e.l.mulVec (X.mulVec v) at h'u
  have hh := congrArg e.v.mulVec h'u
  simp only [Matrix.mulVec_mulVec,←mul_assoc,e.vl,one_mul,Matrix.one_mulVec] at hh
  rw [←hh,←sub_eq_add_neg]
  exact hu

end Variation

namespace MTQuotient
variable {r s : ℕ} {w : ℤ} {a : Fin r → ℤ} {b : Fin s → ℤ} {B : Mat r} {C : Mat s}
    {P : MTQuotient r s}

private theorem strict_point (h : P.Compatible w a B b C) (hb : B.det ≠ 0) (hc : C.det ≠ 0) :
    P.l '' (lie (pointGroup w a B) ∩ endFiltration a B (-1)) =
      P.l '' lie (pointGroup w a B) ∩ endFiltration b C (-1) :=
  h.strict_lie hb hc (rational_pointGroup _ _ _ hb) (torus_le_pointGroup w a B)
    (fun _ ht => h.respects_lie hb ht) (-1)

/-- Strictness is needed at degree minus one. The kernel
condition is stronger and uses degree zero. -/
private theorem horizontal_of_quotient (h : P.Compatible w a B b C) (hb : B.det ≠ 0) (hc : C.det ≠ 0)
    (hk : lieSpace (rational_pointGroup w a B hb) ⊓ P.l.ker ≤ parabolicSpace a B)
    (ht : lie (pointGroup w b C) ⊆ endFiltration b C (-1)) :
    lie (pointGroup w a B) ⊆ endFiltration a B (-1) := by
  intro X hx
  have hi := ht (h.maps_lie hb hc hx)
  have hm : P.l X ∈ P.l '' (lie (pointGroup w a B) ∩ endFiltration a B (-1)) := by
    rw [strict_point h hb hc]
    exact ⟨mem_image_of_mem _ hx,hi⟩
  obtain ⟨Y,⟨hY,hy⟩,he⟩ := hm
  have hd : X - Y ∈ endFiltration a B 0 := by
    rw [endFiltration_zero]
    apply hk
    exact ⟨(lieSpace _).sub_mem hx hY,show P.l (X-Y) = 0 by rw [map_sub,he,sub_self]⟩
  apply (mem_endFiltration_iff hb _ X).mpr
  intro i j hij
  have hu := (mem_endFiltration_iff hb _ _).mp hd i j (by omega)
  rw [map_sub,Matrix.sub_apply,(mem_endFiltration_iff hb _ Y).mp hy i j hij,sub_zero] at hu
  exact hu

end MTQuotient

namespace WeightedVariation

open HodgeSum

variable {A B : ModelObj} {w : ℤ} {V : WeightedVariation A.M w} {W : WeightedVariation B.M w}
    {x : A.X} {y : B.X}

theorem OrbitMatch.horizontal (h : V.OrbitMatch W x y)
    (hW : W.V.data.a (whole B.X) ≤ W.V.data.p (whole B.X)) :
    lie (V.V.markedGroup x x) ⊆ endFiltration V.V.label (V.V.H x x) (-1) := by
  let C := A.product B
  let z : C.X := ⟨x,y⟩
  let U : Variation C.M V.r := V.V.pullback (A.M.regular_fst B.M)
  let T : Variation C.M W.r := W.V.pullback (A.M.regular_snd B.M)
  have hw : U.weight = T.weight := V.weight.trans W.weight.symm
  let J := U.directSum T hw
  let L := projLeft V.r W.r
  let R := projRight V.r W.r
  have hz := J.covers z
  have hR := U.directSum_compatible_right T hw hz
  have hL := U.directSum_compatible_left T hw hz
  have hr : J.ChartQuotient T z z R z := ⟨hz,hz.2,hR⟩
  have hl : J.ChartQuotient U z z L z := ⟨hz,hz.1,hL⟩
  have he : J.chartLieSpace hz ⊓ R.l.ker ≤ parabolicSpace J.label (J.H z z) := by
    have h₀ := (hr.projection hw).increment hz
    rw [show J.pointOrbitRank z = T.pointOrbitRank z from h,sub_self,Filtered.rank] at h₀
    exact inf_eq_left.mp (Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega))
  have hT : lie (pointGroup J.weight T.label (T.H z z)) ⊆ endFiltration T.label (T.H z z) (-1) := by
    rw [show J.weight = T.weight from hw]
    have hG := W.V.rational_genericGroup B.smooth y
    have hi := lieSpace_mono (W.V.markedGroup_rational (W.V.covers y)) hG
      (pointGroup_le _ _ _ hG (W.V.torus_subset_genericGroup y))
    exact fun _ hs => W.V.horizontal_of_filling hW y (hi hs)
  have hB := (J.polarized z z hz).basis
  have hj := MTQuotient.horizontal_of_quotient hR hB (T.polarized z z hz.2).basis he hT
  have hf := MTQuotient.strict_point hL hB (U.polarized z z hz.1).basis
  obtain ⟨_,_,hm,_⟩ := hl.projection rfl
  intro X hX
  have hk : X ∈ (J.chartLieSpace hz).map L.l := by rw [hm]; exact hX
  obtain ⟨Y,hy,rfl⟩ := hk
  exact (hf.subset ⟨Y,⟨hy,hj hy⟩,rfl⟩).2

/-- Any one fiber with a deeper adjoint direction rules out all stable full-period models. -/
theorem MatchedSource.horizontal (h : MatchedSource (A:=A) V) (x : A.X) :
    lie (V.V.markedGroup x x) ⊆ endFiltration V.V.label (V.V.H x x) (-1) := by
  obtain ⟨C,_,W,u,v,hW,hm,he⟩ := matchedSource_iff_generic.mp h
  obtain ⟨y,hy⟩ := (he.plots hm hW).points x
  exact hy.horizontal hW

/-- At a generic fiber the obstruction applies throughout the
marked Hodge domain, including flags outside the period image. -/
theorem OrbitMatch.horizontal_domain (h : V.OrbitMatch W x y)
    (hm : V.V.pointOrbitRank x = V.V.data.a (whole A.X))
    (hW : W.V.data.a (whole B.X) ≤ W.V.data.p (whole B.X))
    {D : Mat V.r} (hd : D ∈ orbitFrames V.V.label (realIdentityGroup (V.V.genericGroup x)) (V.V.H x x)) :
    lie (V.V.genericGroup x) ⊆ endFiltration V.V.label D (-1) := by
  have h₀ := h.horizontal hW
  rw [←V.V.genericGroup_eq_of_max A.smooth (V.V.group_of_max_orbit_smooth A.smooth (mem_univ x) hm)] at h₀
  have hG := V.V.rational_genericGroup A.smooth x
  obtain ⟨_,R,hr,he⟩ := hd
  have hR := realIdentityGroup_subset hr
  have hu := isUnit_iff_ne_zero.mpr (hG.det_ne hR)
  have hj : sandwich R⁻¹ R 1 = 1 := by
    change R⁻¹ * 1 * R = 1
    rw [mul_one,R.nonsing_inv_mul hu]
  intro X hx p v hv
  have hs (k) : step V.V.label D k = R.mulVec '' step V.V.label (V.V.H x x) k :=
    (he k).trans (columnSpace_mul ..)
  rw [hs] at hv ⊢
  obtain ⟨u,hv,rfl⟩ := hv
  let Y := R⁻¹ * X * R
  have hY : Y ∈ lie (V.V.genericGroup x) := hG.sandwich_lie (hG.inv_mem hR) hR hj hx
  refine ⟨Y.mulVec u,h₀ hY p hv,?_⟩
  simp only [Matrix.mulVec_mulVec,Y,←mul_assoc,R.mul_nonsing_inv hu,one_mul]

end WeightedVariation

end
end ZilberPink.Coordinates
