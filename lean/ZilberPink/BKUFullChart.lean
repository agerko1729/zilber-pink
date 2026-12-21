import ZilberPink.BKUChartGain
import ZilberPink.ImmersedDerivative
import ZilberPink.DivisorGeometryRemovable
import ZilberPink.SmoothPiece
import ZilberPink.MTPullbackRanks

/-! Complete a submersive period chart by translated Legendre parameters on a stable open. -/

namespace ZilberPink.Coordinates.Variation

open Set Function Filter Module
open scoped Topology

noncomputable section
variable {B : ModelObj} {r d : ℕ} {x : B.X}

private theorem exists_translates (hb : B.M.StableOverAlgebraics) {j : Fin B.n} (hj : B.M.rep x j ≠ 0) :
    ∃ (U : Set B.X) (b : Fin B.n → ℕ), IsOpen U ∧ x ∈ U ∧ (∀ σ, MapsTo (hb.act σ) U U) ∧
      ∀ y ∈ U, B.M.rep y j ≠ 0 ∧ ∀ i, B.M.chart j y i + b i ≠ 0 ∧ B.M.chart j y i + b i ≠ 1 := by
  choose b h using fun i => exists_nat_gt (1 - (B.M.chart j x i).re)
  let q (i : Fin B.n) : MvPolynomial (Fin B.n) ℂ := MvPolynomial.X i + MvPolynomial.C (b i : ℂ)
  let D i := {y | B.M.rep y j ≠ 0 → MvPolynomial.eval (B.M.chart j y) (q i * (q i - 1)) = 0}
  let U := {y | B.M.rep y j ≠ 0} ∩ ⋂ i, (D i)ᶜ
  have ho : IsOpen U := (B.M.isOpen_chartDomain j).inter
    (isOpen_iInter_of_finite fun _ => (B.M.isClosed_chart_equation _ _).isOpen_compl)
  have he y : y ∈ U ↔ B.M.rep y j ≠ 0 ∧ ∀ i, B.M.chart j y i + b i ≠ 0 ∧ B.M.chart j y i + b i ≠ 1 := by
    simp only [U,D,q,mem_inter_iff,mem_iInter,mem_compl_iff,mem_setOf_eq,map_mul,map_add,map_sub,map_one,
      MvPolynomial.eval_X,MvPolynomial.eval_C,mul_eq_zero,sub_eq_zero]
    exact and_congr_right fun ht => by simp [ht]
  refine ⟨U,b,ho,(he x).mpr ⟨hj,fun i => ?_⟩,fun σ y hy => ?_,fun y => (he y).mp⟩
  · have ht := h i
    constructor <;> intro hz <;> have hw := congrArg Complex.re hz <;> simp at hw <;> linarith
  obtain ⟨hy',hh⟩ := (he y).mp hy
  obtain ⟨hy'',hg⟩ := hb.chart_act σ hy'
  refine (he _).mpr ⟨hy'',fun i => ?_⟩
  rw [hg,comp_apply,←map_natCast σ (b i),←map_add]
  exact ⟨by simpa using σ.injective.ne (hh i).1,by simpa using σ.injective.ne (hh i).2⟩

private theorem translates_separate (L : B.M.LocalPlot univ x d) (j : Fin B.n) (b : Fin B.n → ℕ)
    (hj : ∀ y, B.M.rep y j ≠ 0 ∧ ∀ i, B.M.chart j y i + b i ≠ 0 ∧ B.M.chart j y i + b i ≠ 1)
    (hg : Injective (fderiv ℂ (B.M.chart j ∘ L.g) 0)) (v : Vec d) (hv : v ≠ 0) :
    ∃ A : Legendre.Parameter B.M, fderiv ℂ (A.f ∘ L.g) 0 v ≠ 0 := by
  have hm := hg.ne hv
  rw [map_zero] at hm
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hm
  let A : Legendre.Parameter B.M := {
    f := fun y => B.M.chart j y i + b i
    nonzero := fun y => ((hj y).2 i).1
    ne_one := fun y => ((hj y).2 i).2
    continuous := continuous_iff_continuousAt.mpr fun u =>
      (continuousAt_pi.mp (B.M.continuousAt_chart (hj (B.M.value u)).1) i).add continuousAt_const
    analytic := fun _ f hf => (analyticAt_pi_iff.mp (hf.analytic_chart (hj (f 0)).1) i).add analyticAt_const }
  refine ⟨A,?_⟩
  change fderiv ℂ (fun t => (B.M.chart j ∘ L.g) t i + (b i : ℂ)) 0 v ≠ 0
  rw [fderiv_add_const,fderiv_apply (L.plot.analytic_chart (hj _).1).differentiableAt i]
  exact hi

private theorem complete_on_plot (V : Variation B.M r) (L : B.M.LocalPlot univ x d)
    (h : ∀ v : Vec d, v ≠ 0 → ∃ A : Legendre.Parameter B.M, fderiv ℂ (A.f ∘ L.g) 0 v ≠ 0)
    {F : Vec d → Mat r} (hF : HorizontalFrame V.label (V.H x ∘ L.g) F) :
    ∃ (s : ℕ) (W : Variation B.M s) (K : Vec d → Mat s),
      HorizontalFrame W.label (W.H x ∘ L.g) K ∧ flagRank W.label K = d ∧
      (∀ t, V.pointOrbitRank t ≤ W.pointOrbitRank t) ∧ ∀ Z, W.data.a Z ≤ V.data.a Z + d - flagRank V.label F := by
  have hi : L.g 0 ∈ V.patch x := by rw [L.center]; exact V.covers x
  have hp := L.plot.eventually_of_near (V.openPatch _ _ hi)
  let G := fun t => EndHodge.action (F t)
  have hG : HorizontalFrame V.endomorphisms.label (V.endomorphisms.H x ∘ L.g) G :=
    EndHodge.horizontalFrame hF (hp.mono fun _ ht => (V.polarized _ _ ht).basis)
  have he : (flagDerivative V.endomorphisms.label G).ker = (flagDerivative V.label F).ker := by
    ext v
    rw [LinearMap.mem_ker,LinearMap.mem_ker,flagDerivative_eq_zero_iff hG.flags.self_of_nhds.1,
      flagDerivative_eq_zero_iff hF.flags.self_of_nhds.1]
    exact Set.ext_iff.mp (EndHodge.flagKernel_action _ hF.analytic hF.flags.self_of_nhds.1) v
  have hr := (flagDerivative V.label F).finrank_range_add_finrank_ker
  have hr' := (flagDerivative V.endomorphisms.label G).finrank_range_add_finrank_ker
  rw [he] at hr'
  let m := finrank ℂ (flagDerivative V.label F).ker
  have hd : finrank ℂ (Vec d) = d := by simp [Vec]
  obtain ⟨s,W,K,hK,hk,hl,hz⟩ := complete_flag_rank L h m V.endomorphisms rfl hG (hr'.trans hd).ge
  refine ⟨s,W,K,hK,hk,fun t => ?_,fun Z => ?_⟩
  · have ht := hl (point t)
    rwa [endomorphisms_orbit,domain_point,domain_point] at ht
  have ht := hz Z
  rw [endomorphisms_orbit] at ht
  have hm : flagRank V.label F + m = d := hr.trans hd
  omega

/-- On a stable open through the given point, enlarge the period differential to full
rank. The increase of orbit dimension on every subvariety is at most the dimension
of the original flag kernel. Passing to endomorphisms allows arbitrary input weight. -/
theorem exists_full_chart (V : Variation B.M r) (hb : B.M.StableOverAlgebraics)
    (L : B.M.ImmersedPlot (whole B.X) x d) {F : Vec d → Mat r}
    (hF : HorizontalFrame V.label (V.H x ∘ L.g) F) (hr : (flagRank V.label F : ℤ) = V.data.a (whole B.X)) :
    ∃ (P : SmoothPiece B (whole B.X)) (hp : P.B.M.StableOverAlgebraics) (z : P.B.X) (s : ℕ)
      (W : Variation P.B.M s) (N : P.B.M.ImmersedPlot (whole P.B.X) z d) (K : Vec d → Mat s),
      (∀ σ y, P.val (hp.act σ y) = hb.act σ (P.val y)) ∧ P.val z = x ∧
      HorizontalFrame W.label (W.H z ∘ N.g) K ∧ flagRank W.label K = d ∧ W.data.a (whole P.B.X) = d ∧
      (∀ t, V.pointOrbitRank (P.val t) ≤ W.pointOrbitRank t) ∧
      ∀ Z, W.data.a Z ≤ V.data.a (P.regular.imageClosure Z) + d - V.data.a (whole B.X) := by
  obtain ⟨U,b,ho,hx,ha,hj⟩ := exists_translates hb (L.recovers.self (mem_univ x)).1
  have hu : U ∩ (whole B.X : Set B.X) = U := inter_univ _
  letI := Subtype.irreducibleSpace (show IsIrreducible U from
    hu ▸ SmoothPiece.irreducible_open ho ⟨x,hx,mem_univ x⟩)
  let C : ModelObj := ⟨U,B.n,B.M.restrictOpen ho,B.M.smooth_restrictOpen ho B.smooth⟩
  have hs := B.M.sameCoordinates_restrictOpen ho
  let P : SmoothPiece B (whole B.X) := ⟨C,Subtype.val,hs.regular,hs.isEmbedding,U,ho,Subtype.range_val.trans hu.symm⟩
  have hc : C.M.StableOverAlgebraics := by
    intro σ y
    obtain ⟨c,hn,he⟩ := hb.act_spec σ y.val
    exact ⟨⟨_,ha σ y.property⟩,c,hn,he⟩
  let z : U := ⟨x,hx⟩
  obtain ⟨T,ht⟩ := ProjectiveModel.LocalPlot.exists_restrictOpen (x := z) L.toLocalPlot ho
  have hi (i : Fin B.n) (h : B.M.rep x i ≠ 0) : Injective (fderiv ℂ (C.M.chart i ∘ T.g) 0) := by
    have he : C.M.chart i ∘ T.g =ᶠ[𝓝 0] B.M.chart i ∘ L.g := ht.mono fun _ hy => congrArg (B.M.chart i) hy
    rw [he.fderiv_eq]
    exact L.injective_chart h
  have hT : C.M.Near (T.g 0) (fun y => C.M.rep y T.j ≠ 0) := by
    rw [T.center]
    exact T.recovers.mono fun _ h => (h (mem_univ _)).1
  let N : C.M.ImmersedPlot (whole C.X) z d :=
    ⟨T,T.plot.eventually_of_near hT,hi T.j (T.recovers.self (mem_univ _)).1⟩
  let S := V.pullback P.regular
  have hj' := translates_separate (B := C) T L.j b (fun y => hj _ y.property) (hi _ (hj x hx).1)
  have hf : HorizontalFrame S.label (S.H z ∘ T.g) F := by
    refine ⟨hF.analytic,?_,hF.horizontal⟩
    filter_upwards [ht,hF.flags] with t he hm
    change (F t).det ≠ 0 ∧ ∀ p, step V.label (F t) p = step V.label (V.H x ((Subtype.val ∘ T.g) t)) p
    rwa [he]
  obtain ⟨s,W,K,hK,hk,hlo,hbnd⟩ := complete_on_plot (B := C) S T hj' hf
  have he (Z : Subvariety C.X) : W.data.a Z ≤ V.data.a (P.regular.imageClosure Z) + d - V.data.a (whole B.X) := by
    rw [←(V.pullback_ranks P.regular B.smooth Z).2,←hr]
    exact hbnd Z
  refine ⟨P,hc,z,s,W,N,K,hs.act_eq hc hb,rfl,hK,hk,?_,hlo,he⟩
  have hh := he (whole C.X)
  have hle := V.domain_mono (le_whole (P.regular.imageClosure (whole C.X)))
  have hge := (W.flagRank_le_period (Z := whole C.X) T.plot T.lands
    (by rw [T.center]; exact W.covers z) hK).trans (W.period_le_domain _)
  change W.data.a (whole C.X) = d
  omega

end
end ZilberPink.Coordinates.Variation
