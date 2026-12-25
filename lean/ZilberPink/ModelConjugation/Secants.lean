import ZilberPink.AffinePowerTest
import ZilberPink.ArcSheet
import ZilberPink.ModelConjugation.Dimensions
import ZilberPink.RegularControl

/-!
# Scaled differences in an auxiliary affine space

At a center in a chart, adjoin a multiple of the difference from that
center. Proportionality is given by polynomial equations even though
the scalar can tend to infinity.
-/

namespace ZilberPink.Coordinates.ModelConjugation.Secants
open Set Filter HorizontalDimension
open scoped Topology
open private segre_plot from ZilberPink.AffinePowerTest
noncomputable section
variable (B : ModelObj) {d : ℕ}

abbrev affine := AffinePrincipal.obj (PeriodAffine.unit B.n) one_ne_zero
abbrev space := B.product (affine B)
abbrev π (z : (space B).X) := z.fst
def coord (z : (space B).X) : Vec B.n := Fin.tail ((PeriodAffine.model B.n).chart 0 z.snd)

theorem regular : (space B).M.RegularInCharts B.M (π B) := B.M.regular_fst _
theorem regular_coord : ScalarVec (space B) (coord B) :=
  fun i => (AffinePrincipal.sliceCoord_regular _ one_ne_zero i).comp (B.M.regular_snd (affine B).M)

def Related (j : Fin B.n) (x : B.X) (z : (space B).X) : Prop :=
  B.M.rep (π B z) j ≠ 0 → ∀ i k, (B.M.chart j (π B z) i - B.M.chart j x i) * coord B z k =
    (B.M.chart j (π B z) k - B.M.chart j x k) * coord B z i

theorem closed_related (j : Fin B.n) (x : B.X) : IsClosed {z | Related B j x z} := by
  let l : Fin (space B).n := Segre.index j (0 : Fin (B.n+1))
  let p (i k : Fin B.n) : PrimeChart.Pol (space B).n :=
    (MvPolynomial.X (Segre.index i (0 : Fin (B.n+1))) - MvPolynomial.C (B.M.chart j x i)) *
      MvPolynomial.X (Segre.index j k.succ)
  have he (z : (space B).X) (h : B.M.rep (π B z) j ≠ 0) (i k) :
      MvPolynomial.eval ((space B).M.chart l z) (p i k) =
        (B.M.chart j (π B z) i - B.M.chart j x i) * coord B z k := by
    have ha := B.M.segre_chart_col (PeriodAffine.model B.n) (u := z) (i := j)
      (AffinePrincipal.nonzero (PeriodAffine.unit B.n) z.snd)
    have hb := B.M.segre_chart_row (PeriodAffine.model B.n) (u := z) (j := 0) h
    let a : Vec (B.n*(B.n+1)) := (space B).M.chart l z
    change MvPolynomial.eval a ((MvPolynomial.X (Segre.index i (0 : Fin (B.n+1))) -
      MvPolynomial.C (B.M.chart j x i)) * MvPolynomial.X (Segre.index j k.succ)) = _
    simp only [map_mul,map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C]
    exact congrArg₂ (fun a b : ℂ => (a-B.M.chart j x i)*b) (congrFun ha i) (congrFun hb k.succ)
  have hl (z : (space B).X) : (space B).M.rep z l ≠ 0 ↔ B.M.rep (π B z) j ≠ 0 :=
    (B.M.segre_nonzero_iff (affine B).M).trans (and_iff_left (AffinePrincipal.nonzero _ z.snd))
  have h : {z | Related B j x z} = ⋂ i, ⋂ k, {z | (space B).M.rep z l ≠ 0 →
      MvPolynomial.eval ((space B).M.chart l z) (p i k - p k i) = 0} := by
    ext z
    simp only [mem_setOf_eq,mem_iInter,Related,hl,map_sub,sub_eq_zero]
    constructor
    · intro h i k hz
      rw [he z hz,he z hz]
      exact h hz i k
    intro h hz i k
    simpa only [he z hz] using h i k hz
  rw [h]
  exact isClosed_iInter fun i => isClosed_iInter fun k => (space B).M.isClosed_chart_equation l _

theorem related_scale {j : Fin B.n} {x : B.X} {z : (space B).X}
    (h : Related B j x z) (hx : B.M.rep x j ≠ 0) (hz : B.M.rep (π B z) j ≠ 0) (hne : π B z ≠ x) :
    ∃ c : ℂ, c • (B.M.chart j (π B z) - B.M.chart j x) = coord B z := by
  have hn : B.M.chart j (π B z) ≠ B.M.chart j x := fun he => hne (B.M.eq_of_chart_eq hz hx he)
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hn
  refine ⟨coord B z k / (B.M.chart j (π B z) k - B.M.chart j x k),funext fun i => ?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,div_mul_eq_mul_div,div_eq_iff (sub_ne_zero.mpr hk)]
  rw [mul_comm, h hz i k,mul_comm]

def Witness (Y : Subvariety B.X) (j : Fin B.n) (x : B.X) (v : Vec B.n) : Prop :=
  ∃ (Z : Subvariety (space B).X) (z : (space B).X), z ∈ (Z : Set (space B).X) ∧ π B z = x ∧
    coord B z = v ∧ (∀ y ∈ (Z : Set (space B).X), π B y ∈ (Y : Set B.X) ∧ Related B j x y) ∧
    ∃ y ∈ (Z : Set (space B).X), π B y ≠ x

/-- One set of coefficients works for arbitrary centers, charts and members. -/
theorem transport : ∃ S : Finset ℂ, ∀ σ, Fix σ S → ∀ (A : Action B σ) Y j x v,
    Witness B Y j x v → Witness B (A.var Y) j (A.e x) (σ ∘ v) := by
  obtain ⟨S,hS⟩ := parameters_action (space B)
  obtain ⟨T,hT⟩ := parameters_map (space B) B (regular B)
  obtain ⟨R,hR⟩ := parameters_all fun i => parameters_scalar _ (regular_coord B i)
  refine ⟨S ∪ T ∪ R,?_⟩
  rintro σ hσ A Y j x v ⟨Z,z,hz,hx,hv,h,⟨w,hw,hn⟩⟩
  have h' := hσ.mono Finset.subset_union_left
  obtain ⟨D⟩ := hS σ (h'.mono Finset.subset_union_left)
  have ht := hT σ (h'.mono Finset.subset_union_right) D A
  have hr (u) : coord B (D.e u) = σ ∘ coord B u :=
    funext fun i => hR σ (hσ.mono Finset.subset_union_right) i D u
  refine ⟨D.var Z,D.e z,(D.mem Z z).mpr hz,by rw [ht,hx],by rw [hr,hv],?_,
    D.e w,(D.mem Z w).mpr hw,by rw [ht];exact A.e.injective.ne hn⟩
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨hy,he⟩ := h y hy
  refine ⟨by rw [ht,A.mem];exact hy,?_⟩
  unfold Related
  rw [ht,A.rep_ne,hr,A.chart,A.chart]
  intro hm i k
  simpa only [Function.comp_apply,map_mul,map_sub] using congrArg σ (he hm i k)

end
end ZilberPink.Coordinates.ModelConjugation.Secants

/-!
## An algebraic secant witness for each nonzero analytic velocity

Divide the difference from the center along a parameter line
by the line parameter. The divided difference extends analytically
across zero with the selected velocity as its value there.
-/

namespace ZilberPink.Coordinates.ModelConjugation.Secants
open Filter Set HorizontalDimension
open scoped Topology
open private segre_plot from ZilberPink.AffinePowerTest
noncomputable section
variable {B : ModelObj} {d : ℕ} {g : Vec d → B.X}

theorem witness_plot (hg : B.M.Plot g) {Y : Subvariety B.X} (hy : ∀ᶠ t in 𝓝 0, g t ∈ (Y : Set B.X))
    {j : Fin B.n} (hj : B.M.rep (g 0) j ≠ 0) (v : Vec d) (hn : fderiv ℂ (B.M.chart j ∘ g) 0 v ≠ 0) :
    Witness B Y j (g 0) (fderiv ℂ (B.M.chart j ∘ g) 0 v) := by
  let b := fun t : ℂ => t • v
  have hb : AnalyticAt ℂ b 0 := analyticAt_id.smul analyticAt_const
  have h₀ : b 0 = 0 := zero_smul _ _
  let f := B.M.chart j ∘ g ∘ b
  have hf := hg.analytic_chart hj
  have ha : AnalyticAt ℂ f 0 := hf.comp_of_eq hb h₀
  let w := dslope f 0
  have hw : AnalyticAt ℂ w 0 := by
    obtain ⟨p,hp⟩ := ha
    exact ⟨_,hp.has_fpower_series_dslope_fslope⟩
  have hw₀ : w 0 = fderiv ℂ (B.M.chart j ∘ g) 0 v := by
    have hd : HasDerivAt b v 0 := by simpa using (hasDerivAt_id' (0:ℂ)).smul_const v
    rw [show w 0 = deriv f 0 from dslope_same f 0]
    have hh := ((show DifferentiableAt ℂ (B.M.chart j ∘ g) (b 0) from h₀.symm ▸ hf.differentiableAt)
      |>.hasFDerivAt.comp_hasDerivAt 0 hd).deriv
    rwa [h₀] at hh
  let e : Vec 1 →L[ℂ] ℂ := ContinuousLinearMap.proj 0
  let k : Vec 1 → (space B).X := fun t => ⟨g (b (e t)),PeriodAffine.into (w (e t))⟩
  have ht : Tendsto (b ∘ e) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_apply,map_zero,h₀] using (hb.comp_of_eq (e.analyticAt 0) (map_zero e)).continuousAt.tendsto
  have hk : (space B).M.Plot k := by
    apply segre_plot
    · refine ⟨j,ht.eventually (hg.eventually_of_near (B.M.near_of_isOpen (B.M.isOpen_chartDomain j) hj)),?_⟩
      exact ha.comp_of_eq (e.analyticAt 0) (map_zero e)
    refine ⟨(0 : Fin (B.n+1)),.of_forall fun _ => AffinePrincipal.nonzero _ _,?_⟩
    have hh : AnalyticAt ℂ (fun t : Vec 1 => (Fin.cons 1 (w (e t)) : Vec (B.n+1))) 0 :=
      analyticAt_pi_iff.mpr (Fin.cases analyticAt_const
        (analyticAt_pi_iff.mp (hw.comp_of_eq (e.analyticAt 0) (map_zero e))))
    exact hh.congr (.of_forall fun t => (PeriodAffine.chart_into (w (e t))).symm)
  have he (t) : coord B (k t) = w (e t) := by
    change Fin.tail ((PeriodAffine.model B.n).chart 0 (PeriodAffine.into (w (e t)))) = _
    rw [PeriodAffine.chart_into,Fin.tail_cons]
  obtain ⟨Z,hZ⟩ := exists_locus (B := space B) hk
  refine ⟨Z,k 0,hZ.lands.self_of_nhds,congrArg g h₀,by rw [he,map_zero,hw₀],?_,?_⟩
  · have hp := hZ.minimal _ (Y.isClosed.preimage (regular B).continuous) (ht.eventually hy)
    have hr : (Z : Set (space B).X) ⊆ {z | Related B j (g 0) z} := by
      apply hZ.minimal _ (closed_related B j (g 0))
      refine .of_forall fun t _ i a => ?_
      have hs : e t • w (e t) = B.M.chart j (π B (k t)) - B.M.chart j (g 0) := by
        have hh := sub_smul_dslope f 0 (e t)
        rw [sub_zero,show f 0 = B.M.chart j (g 0) from congrArg (B.M.chart j ∘ g) h₀] at hh
        exact hh
      have h (l) : B.M.chart j (π B (k t)) l - B.M.chart j (g 0) l = e t * w (e t) l :=
        (congrFun hs l).symm
      rw [h,h,he]
      ring
    exact fun y hy => ⟨hp hy,hr hy⟩
  by_contra! hd
  have ha' : Tendsto (fun z : ℂ => fun _ : Fin 1 => z) (𝓝 0) (𝓝 0) :=
    (continuous_pi (fun _ : Fin 1 => continuous_id)).tendsto 0
  have hh : f =ᶠ[𝓝 0] fun _ => B.M.chart j (g 0) :=
    (ha'.eventually hZ.lands).mono fun t ht => congrArg (B.M.chart j) (hd _ ht)
  apply hn
  rw [←hw₀,show w 0 = deriv f 0 from dslope_same f 0,hh.deriv_eq,deriv_const]

end
end ZilberPink.Coordinates.ModelConjugation.Secants

/-!
## A group bound along a sequence of secants

The projected algebraic locus of an individual secant may be
smaller than the original member. Use its own regular part to
propagate one rational group along a punctured arc and to its
possibly singular endpoint.
-/

namespace ZilberPink.Coordinates.ModelConjugation.Secants
open Set Filter
open scoped Topology
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)
  {Y : Subvariety B.X} {j : Fin B.n} {x : B.X} {v : Vec B.n}

theorem controlled (hj : B.M.rep x j ≠ 0) (h : Witness B Y j x v) :
    ∃ (G : Set (Mat r)) (hG : RationalGroup G), V.markedGroup x x ⊆ G ∧
      Filtered.rank (parabolicSpace V.label (V.H x x)) (lieSpace hG) ≤ V.data.a Y ∧
      ∃ (u : ℝ → B.X) (c : ℝ → ℂ), Tendsto (B.M.point ∘ u) (𝓝[>] 0) (𝓝 (B.M.point x)) ∧
        (∀ᶠ t in 𝓝[>] (0:ℝ), V.markedGroup x (u t) ⊆ G) ∧
        Tendsto (fun t => c t • (B.M.chart j (u t) - B.M.chart j x)) (𝓝[>] 0) (𝓝 v) := by
  classical
  obtain ⟨Z,z,hz,hx,hv,hl,w,hw,hw'⟩ := h
  let C := space B
  let W := (regular B).imageClosure Z
  have hi (y) (hy : y ∈ (Z : Set C.X)) : π B y ∈ (W : Set B.X) := subset_closure ⟨y,hy,rfl⟩
  have hW : W ≤ Y := closure_minimal (image_subset_iff.mpr fun y hy => (hl y hy).1) Y.isClosed
  obtain ⟨E,hE,hn,hreg⟩ := B.M.generic_immersedPlot W
  let R := E ∪ {x}
  have hR : IsClosed R := hE.union isClosed_singleton
  have hnot : ¬(Z : Set C.X) ⊆ π B ⁻¹' R := by
    intro h'
    have ht : (W : Set B.X) ⊆ R := closure_minimal (image_subset_iff.mpr h') hR
    obtain ⟨y,hy,hy',hy''⟩ := W.isIrreducible.2 Eᶜ {x}ᶜ hE.isOpen_compl isClosed_singleton.isOpen_compl
      (not_subset.mp hn) ⟨π B w,hi w hw,hw'⟩
    exact (ht hy).elim hy' hy''
  have hnear : B.M.Near (π B z) (fun t => t ∈ V.patch x ∧ B.M.rep t j ≠ 0) := by
    rw [hx]
    exact (V.openPatch x x (V.covers x)).and (B.M.near_of_isOpen (B.M.isOpen_chartDomain j) hj)
  obtain ⟨a,ha,ha₀,ha'⟩ := C.M.exists_arc_diff (hR.preimage (regular B).continuous) hnot hz
    ((regular B).preimage_near hnear)
  let u := π B ∘ a
  have hu₀ : u 0 = x := (congrArg (π B) ha₀).trans hx
  have hu : ContinuousOn (B.M.point ∘ u) (Icc 0 1) := (regular B).onPoints.continuous.comp_continuousOn ha
  have hUy : ∀ t ∈ Icc (0:ℝ) 1, u t ∈ (W : Set B.X) ∩ V.patch x := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht'
    · rw [hu₀]; exact ⟨hx ▸ hi z hz,V.covers x⟩
    have h := ha' t ⟨ht',ht.2⟩
    exact ⟨hi _ h.2.1,h.1.1⟩
  have hUe (t) (ht : t ∈ Ioc (0:ℝ) 1) : u t ∉ E := fun he => (ha' t ht).2.2 (.inl he)
  have h1 := hUy 1 ⟨zero_le_one,le_rfl⟩
  obtain ⟨P⟩ := hreg _ h1.1 (hUe 1 ⟨zero_lt_one,le_rfl⟩)
  obtain ⟨y,hy,_,hy',hg,_,hr,_⟩ := V.local_control P.toLocalPlot h1.2 (B.M.near_of_isOpen isOpen_univ (mem_univ _))
  let G := V.markedGroup x y
  have hG : RationalGroup G := V.markedGroup_rational hy'
  obtain ⟨_,hG₀,hGr⟩ := V.orbitSheet_of_arc B.smooth hG hreg hu hUy hUe hg
  rw [hu₀] at hG₀ hGr
  have hh := V.mem_orbitSheet_on_arc hreg (hu.mono Ioc_subset_Icc_self)
    (fun t ht => hUy t (Ioc_subset_Icc_self ht)) hUe hg
  have hf : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc (0:ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  have ht : 𝓝[>] (0:ℝ) ≤ 𝓝[Icc 0 1] (0:ℝ) :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (hf.mono fun _ ht => Ioc_subset_Icc_self ht))
  have hu' : Tendsto (B.M.point ∘ u) (𝓝[>] 0) (𝓝 (B.M.point x)) := by
    simpa only [Function.comp_apply,hu₀] using (hu 0 ⟨le_refl _,zero_le_one⟩).tendsto.mono_left ht
  have hC : ContinuousAt (coord B ∘ C.M.value) (C.M.point z) := by
    let M := PeriodAffine.model B.n
    have h := (M.continuousAt_chart (AffinePrincipal.nonzero _ z.snd)).comp_of_eq
      (B.M.regular_snd M).onPoints.continuous.continuousAt (show (B.M.regular_snd M).onPoints (C.M.point z) = M.point z.snd from rfl)
    exact continuousAt_pi.mpr fun i => (continuous_apply i.succ).continuousAt.comp h
  have ha'' : Tendsto (C.M.point ∘ a) (𝓝[>] 0) (𝓝 (C.M.point z)) := by
    simpa only [Function.comp_apply,ha₀] using (ha 0 ⟨le_refl _,zero_le_one⟩).tendsto.mono_left ht
  have hs : ∀ t : ℝ, ∃ c : ℂ, t ∈ Ioc (0:ℝ) 1 → c • (B.M.chart j (u t) - B.M.chart j x) = coord B (a t) := by
    intro t
    by_cases he : t ∈ Ioc (0:ℝ) 1
    · have h := ha' t he
      obtain ⟨c,hc⟩ := related_scale B (hl _ h.2.1).2 hj h.1.2 (fun hh => h.2.2 (.inr hh))
      exact ⟨c,fun _ => hc⟩
    exact ⟨0,fun h => (he h).elim⟩
  choose c hc using hs
  refine ⟨G,hG,hG₀,(hGr.trans hr).trans_le ((V.domain_isGreatest Y).2 ⟨y,hW hy,rfl⟩),u,c,hu',?_,?_⟩
  · exact hf.mono fun t ht => ((hh ht).2.2.self (hh ht).1).2
  have h' : Tendsto (coord B ∘ a) (𝓝[>] 0) (𝓝 v) := hv ▸ hC.tendsto.comp ha''
  exact h'.congr' (hf.mono fun t ht => (hc t ht).symm)

end
end ZilberPink.Coordinates.ModelConjugation.Secants
