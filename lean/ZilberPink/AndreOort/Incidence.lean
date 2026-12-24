import ZilberPink.AndreOort.PeriodCoordinates
import ZilberPink.AndreOort.Translations

/-! # Holomorphic equations through the translated samples -/

namespace ZilberPink.Legendre.HeckeExcess.CuspBox
open Set Filter Coordinates HorizontalDimension TriangleCusp ComplexGerms MvPolynomial
open scoped Topology
noncomputable section
variable {k m : ℕ}
abbrev Model (k : ℕ) := Space (power k).n k
variable (T : RatioChart (power k) k)

def js (i : Fin k) (x : (power k).X) := jInvariant (parameters x i)

def locus (F : Finset (PrimeChart.Pol (power k).n)) : Set (Model k) :=
  {s | s.1 T.j = 1 ∧ (∀ f ∈ F, eval s.1 f = 0) ∧ ∀ i,
    Delta.jNum (nome s i) * eval s.1 (T.den i) = eval s.1 (T.num i) * Delta.jDen (nome s i)}

def sample (Y : Subvariety (power k).X) : Set (Model k) :=
  {s | ∃ (n : Fin k → ℕ) (x : (power k).X), T.valid js x ∧
    point x ∈ optima (joint k).V.data.e (inside (Y : Set (power k).X)) ∧
    (power k).M.chart T.j x = s.1 ∧ s.2.2 = controls n ∧
    ∀ i, 0 < (first n s i).im ∧ Delta.J (first n s i) + 768 = js i x}

def MemberForms (Y : Subvariety (power k).X) (F D : Finset (PrimeChart.Pol (power k).n)) :=
  ∀ v, (∃ x ∈ (Y : Set (power k).X), (power k).M.rep x T.j ≠ 0 ∧ (power k).M.chart T.j x = v) ↔
    v T.j = 1 ∧ (∀ f ∈ F, eval v f = 0) ∧ ∃ p ∈ D, eval v p ≠ 0

variable {T} {Y : Subvariety (power k).X} {F D : Finset (PrimeChart.Pol (power k).n)}

theorem sample_sub (h : MemberForms T Y F D) : sample T Y ⊆ locus T F := by
  rintro s ⟨n,x,hx,ho,he,hp,hm⟩
  obtain ⟨h₁,h₂,_⟩ := (h _).mp ⟨x,ho.1 (mem_singleton x),hx.1,he⟩
  refine ⟨h₁,h₂,fun i => ?_⟩
  obtain ⟨ha,hb⟩ := hx.2.self_of_nhds i
  rw [he] at ha hb
  obtain ⟨hc,hd⟩ := Delta.nome_jRatio (hm i).1
  rw [nome_eq hp]
  exact (div_eq_div_iff hc ha).mp (hd.symm.trans ((hm i).2.trans hb))

theorem analytic_locus {P : Vec m → Model k} (hP : AnalyticAt ℂ P 0)
    (h : ∀ i, ‖nome (P 0) i‖ < 1) : ZerosAt (P ⁻¹' locus T F) 0 := by
  have ha := analyticAt_pi_iff.mp (analyticAt_fst.comp hP)
  have hform (f : PrimeChart.Pol (power k).n) : AnalyticAt ℂ (fun t => eval (P t).1 f) 0 :=
    AnalyticAt.aeval_mvPolynomial ha f
  let f := fun t (a : F) => eval (P t).1 a.val
  let g := fun t i => Delta.jNum (nome (P t) i) * eval (P t).1 (T.den i) -
    eval (P t).1 (T.num i) * Delta.jDen (nome (P t) i)
  have hx : AnalyticAt ℂ (fun t => (P t).1 T.j - 1) 0 := (ha T.j).sub analyticAt_const
  have hf : AnalyticAt ℂ f 0 := analyticAt_pi_iff.mpr fun i => hform _
  have hg : AnalyticAt ℂ g 0 := by
    refine analyticAt_pi_iff.mpr fun i => ?_
    obtain ⟨hd,hn⟩ := Delta.analytic_jRatio (h i)
    have hu := analytic_nome hP i
    exact ((hn.comp_of_eq hu rfl).mul (hform _)).sub ((hform _).mul (hd.comp_of_eq hu rfl))
  apply ((ZerosAt.finiteDimensional hx).inter
    ((ZerosAt.finiteDimensional hf).inter (ZerosAt.finiteDimensional hg))).congr
  exact .of_forall fun t => by
    simp only [locus,mem_preimage,mem_inter_iff,mem_setOf_eq,sub_eq_zero,_root_.funext_iff,f,g,Pi.zero_apply,
      Subtype.forall]

theorem lift_sample (h : MemberForms T Y F D) {x : (power k).X} {n : Fin k → ℕ}
    {P : Vec m → Model k} (hP : AnalyticAt ℂ P 0) (h₀ : x ∈ (Y : Set (power k).X))
    (hx : T.valid js x) (he : (power k).M.chart T.j x = (P 0).1)
    (hpos : ∀ i, 0 < (first n (P 0) i).im)
    (hp : ∀ᶠ t in 𝓝 0, (P t).2.2 = controls n) (hw : ∀ᶠ t in 𝓝 0, P t ∈ locus T F) :
    ∃ g : Vec m → (power k).X, (power k).M.Plot g ∧ g 0 = x ∧
      ∀ᶠ t in 𝓝 0, g t ∈ (Y : Set (power k).X) ∧ (power k).M.chart T.j (g t) = (P t).1 ∧
        ∀ i, 0 < (first n (P t) i).im ∧ Delta.J (first n (P t) i) + 768 = js i (g t) := by
  classical
  let B := power k
  have ha : AnalyticAt ℂ (fun u => (P u).1) 0 := analyticAt_fst.comp hP
  obtain ⟨p,hpD,hn⟩ := ((h _).mp ⟨x,h₀,hx.1,he⟩).2.2
  have hb : AnalyticAt ℂ (fun u => eval (P u).1 p) 0 :=
    AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp ha) p
  let R := fun t y => y ∈ (Y : Set B.X) ∧ B.M.rep y T.j ≠ 0 ∧ B.M.chart T.j y = (P t).1
  have hu : ∀ᶠ t in 𝓝 0, ∃ y, R t y := by
    filter_upwards [hw, hb.continuousAt.eventually_ne hn] with t ht hn
    exact (h _).mpr ⟨ht.1,ht.2.1,p,hpD,hn⟩
  let g := fun t => if h : ∃ y, R t y then h.choose else x
  have hg : ∀ᶠ t in 𝓝 0, R t (g t) := by
    filter_upwards [hu] with t ht
    simp only [g,dif_pos ht]
    exact ht.choose_spec
  have hc := hg.self_of_nhds
  have hcg : g 0 = x := B.M.eq_of_chart_eq hc.2.1 hx.1 (hc.2.2.trans he.symm)
  have hf : B.M.Plot g := ⟨T.j,hg.mono fun _ h => h.2.1,ha.congr (hg.mono fun _ h => h.2.2.symm)⟩
  have hv : ∀ᶠ t in 𝓝 0, ∀ i, 0 < (first n (P t) i).im := by
    apply eventually_all.mpr
    intro i
    exact (Complex.continuous_im.continuousAt.comp
      (analyticAt_pi_iff.mp (analytic_first n hP) i).continuousAt).eventually (lt_mem_nhds (hpos i))
  have hr := hx.2
  rw [← hcg] at hr
  refine ⟨g,hf,hcg,?_⟩
  have hnear := hf.eventually_of_near (B.M.near_of_isOpen isOpen_interior (mem_interior_iff_mem_nhds.mpr hr))
  filter_upwards [hg,hp,hw,hv,hnear] with t ht hp hw hv hr
  refine ⟨ht.1,ht.2.2,fun i => ⟨hv i,?_⟩⟩
  obtain ⟨hden,he⟩ := interior_subset hr i
  obtain ⟨hden',he'⟩ := Delta.nome_jRatio (hv i)
  rw [he',he,div_eq_div_iff hden' hden,ht.2.2,← nome_eq hp]
  exact hw.2.2 i

end
end ZilberPink.Legendre.HeckeExcess.CuspBox

/-!
## Uniform counting with a fixed translation

Complexifying the pair of initially conjugate periods gives the roots
of a quadratic. The coefficients of the quadratic are the rational
witness coordinates up to a fixed scale on each fiber.
-/

namespace ZilberPink.Legendre.HeckeExcess.CuspBox
open Set Filter Coordinates HorizontalDimension TriangleCusp
open scoped Topology
noncomputable section
variable {k r d : ℕ} {T : RatioChart (power k) k} {Y : Subvariety (power k).X}
    {F D : Finset (PrimeChart.Pol (power k).n)}

/-- The chart and the two lists of periods recover the whole input
on a fiber, so immersion is preserved in the joint graph. -/
private theorem immersive {P : Vec r → Model k} {Q : Model k → Vec r}
    (hQ : ∀ x, AnalyticAt ℂ Q x) (hrec : Function.LeftInverse Q P)
    {g : Vec d → Vec r} (hi : Function.Injective (fderiv ℂ g 0))
    {n : Fin k → ℕ} {v : Vec d → Vec (power k).n}
    (hv : AnalyticAt ℂ v 0) (hP : AnalyticAt ℂ (P ∘ g) 0)
    (he : ∀ᶠ t in 𝓝 0, v t = (P (g t)).1 ∧ (P (g t)).2.2 = controls n) :
    Function.Injective (fderiv ℂ (fun t => (v t, first n (P (g t)), second n (P (g t)))) 0) := by
  let h := fun t => (v t, first n (P (g t)), second n (P (g t)))
  let A := fun u : Vec (power k).n × Vec k × Vec k => Q (box u.1 n u.2.1 u.2.2)
  have hh : AnalyticAt ℂ h 0 := hv.prod ((analytic_first n hP).prod (analytic_second n hP))
  have ha : AnalyticAt ℂ A (h 0) := (hQ _).comp (analytic_box n _)
  have hg : g =ᶠ[𝓝 0] A ∘ h := by
    filter_upwards [he] with t ht
    change g t = Q (box (v t) n (first n (P (g t))) (second n (P (g t))))
    rw [ht.1, rebox ht.2, hrec]
  have H := (ha.differentiableAt.hasFDerivAt.comp _ hh.differentiableAt.hasFDerivAt).congr_of_eventuallyEq hg
  intro i j heq
  apply hi
  rw [H.fderiv]
  exact congrArg (fderiv ℂ A (h 0)) heq

private theorem rank (h : MemberForms T Y F D) {P : Vec r → Model k} {Q : Model k → Vec r}
    (hP : ∀ t, AnalyticAt ℂ P t) (hQ : ∀ x, AnalyticAt ℂ Q x) (hrec : Function.LeftInverse Q P)
    (hz : ∀ i, ‖nome (P 0) i‖ < 1) :
    FiberRank (P ⁻¹' sample T Y) (P ⁻¹' locus T F) (Prod.fst ∘ P) (witness ∘ P) (parameter ∘ P) := by
  refine ⟨fun _ hx => sample_sub h hx, analytic_locus (hP 0) hz, analyticAt_fst.comp (hP 0),
    analytic_witness (hP 0), analytic_parameter (hP 0),?_⟩
  rintro d q g hg ⟨n,x,hx,ho,he,hn,hm⟩ hl hi hp hd hq
  have hPg : AnalyticAt ℂ (P ∘ g) 0 := (hP _).comp hg
  have hpar : ∀ᶠ t in 𝓝 0, (P (g t)).2.2 = controls n := hp.mono fun _ ht => (param_eq ht).trans hn
  obtain ⟨a,ha,ha₀,heq⟩ := lift_sample h hPg (ho.1 (mem_singleton _)) hx he (fun i => (hm i).1) hpar hl
  have hj : (power k).M.rep (a 0) T.j ≠ 0 := ha₀.symm ▸ hx.1
  have hd' := immersive hQ hrec hi (ha.analytic_chart hj) hPg
    (heq.and hpar |>.mono fun _ ht => ⟨ht.1.2.1, ht.2⟩)
  have hc := cm_germ (Y := Y) (h := fun i => (n i + 1 : ℂ)^2) ha
    (analytic_first n hPg) (analytic_second n hPg)
    (hpar.mono fun _ ht => vieta ht) hd (ha₀.symm ▸ ho) (heq.mono fun _ ht => ht.1)
    (heq.mono fun _ ht => ht.2.2) hj hd' hq
  filter_upwards [hc,heq] with t ht hv
  exact hv.2.1.symm.trans ((congrArg ((power k).M.chart T.j) (ht.trans ha₀)).trans he)

theorem count_at (T : RatioChart (power k) k) (Y : Subvariety (power k).X)
    {z : Model k} (hz : ∀ i, ‖nome z i‖ < 1) (m : ℕ) :
    ∃ U ∈ 𝓝 z, ∃ B : ℝ, 1 ≤ B ∧ ∀ H ≥ B, ∀ {I : Type} (x : I → Model k) (E : Finset I),
      (∀ i∈E, x i ∈ sample T Y ∩ U) → Cuts.Single (parameter ∘ x) E →
      (∀ i∈E, BoundedRatios (witness (x i)) (H^m)) → InjOn (Prod.fst ∘ x) E →
      (E.card : ℝ) ≤ B * H^(Cuts.cost (k+k)) := by
  let e := (Module.finBasis ℂ (Model k)).equivFun.toContinuousLinearEquiv
  let P := fun t => z + e.symm t
  let Q := fun y => e (y - z)
  have hP t : AnalyticAt ℂ P t := analyticAt_const.add (e.symm.toContinuousLinearMap.analyticAt _)
  have hQ y : AnalyticAt ℂ Q y := (e.toContinuousLinearMap.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  have hrec : Function.LeftInverse Q P := fun t => by simp [P,Q]
  have hrec' y : P (Q y) = y := by simp [P,Q]
  obtain ⟨F,D,h⟩ := member_equations Y
  have hr := rank (T := T) (Y := Y) (F := F) (D := D) (h T.j) hP hQ hrec (by simpa [P] using hz)
  obtain ⟨U,hU,B,hB,hb⟩ := hr.count m
  have hu : Q ⁻¹' U ∈ 𝓝 z := (hQ z).continuousAt.preimage_mem_nhds (by simpa [Q] using hU)
  refine ⟨_,hu,B,hB,fun H hH I x E he hp hw hi => ?_⟩
  apply hb H hH (Q ∘ x) E
  · intro i hh
    exact ⟨by simpa only [mem_preimage,Function.comp_apply,hrec'] using (he i hh).1, (he i hh).2⟩
  · simpa only [Cuts.Single,Function.comp_apply,hrec'] using hp
  · simpa only [Function.comp_apply,hrec'] using hw
  simpa only [InjOn,Function.comp_apply,hrec'] using hi

end
end ZilberPink.Legendre.HeckeExcess.CuspBox
