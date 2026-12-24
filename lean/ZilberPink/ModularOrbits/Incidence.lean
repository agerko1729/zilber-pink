import ZilberPink.AndreOort.Incidence
import ZilberPink.ModularOrbits.Periods

/-!
# Fractional linear equations in translated period coordinates

Multiplication by the reciprocal of one plus the shift extends the
equations holomorphically to the boundary of the parameter space.
-/

namespace ZilberPink.Legendre.HeckeExcess.RelationBox
open Set Filter Coordinates HorizontalDimension TriangleCusp CuspBox ComplexGerms
open scoped Topology
noncomputable section

abbrev Data (k : ℕ) := (Vec (power k).n × Vec k × (Vec k × Vec k)) × Vec (k*4)

variable {k d : ℕ}

def period (p : Data k) : CuspBox.Model k := (p.1.1,(p.1.2.1,0),p.1.2.2)

def pack (v : Vec (power k).n) (n : Fin k → ℕ) (z : Vec k) (w : Vec (k*4)) : Data k :=
  ((v,z - CuspBox.shift n,controls n),w)

theorem first_pack (v : Vec (power k).n) (n : Fin k → ℕ) (z : Vec k) (w : Vec (k*4)) :
    CuspBox.first n (period (pack v n z w)) = z := sub_add_cancel ..

theorem unpack {p : Data k} {n : Fin k → ℕ} (h : (period p).2.2 = controls n) :
    pack p.1.1 n (CuspBox.first n (period p)) p.2 = p := by
  simp [pack,CuspBox.first,period,←h]

def scale (p : Data k) (i : Fin k) := p.1.2.2.1 i

def scaled (p : Data k) (i : Fin k) := scale p i * p.1.2.1 i + Complex.I * (1 - scale p i)

def form (r : Fin k → Fin k) (p : Data k) (i : Fin k) :=
  (entry p.2 i 0 * scaled p (r i) + entry p.2 i 1 * scale p (r i)) * scaled p i -
  (entry p.2 i 2 * scaled p (r i) + entry p.2 i 3 * scale p (r i)) * scale p i

theorem form_iff {p : Data k} {n : Fin k → ℕ} (h : (period p).2.2 = controls n) (r : Fin k → Fin k) :
    form r p = 0 ↔ HeckeEquation r (CuspBox.first n (period p)) p.2 := by
  let z := CuspBox.first n (period p)
  have hn (i) : (n i + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n i)
  have he (i) : scale p i = (n i + 1 : ℂ)⁻¹ := congrFun (congrArg Prod.fst h) i
  have hs (i) : scaled p i = scale p i * z i := by
    simp only [scaled,he,z,CuspBox.first,period,Pi.add_apply,CuspBox.shift]
    field_simp [hn]
    ring
  have hf (i) : form r p i = (scale p i * scale p (r i)) *
      ((entry p.2 i 0 * z (r i) + entry p.2 i 1) * z i -
        (entry p.2 i 2 * z (r i) + entry p.2 i 3)) := by rw [form,hs,hs]; ring
  have hne (i) : scale p i ≠ 0 := by rw [he]; exact inv_ne_zero (hn i)
  simp only [_root_.funext_iff,Pi.zero_apply,hf,mul_eq_zero,hne,false_or,sub_eq_zero]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {a : E} {P : E → Data k}

theorem analytic_period (h : AnalyticAt ℂ P a) : AnalyticAt ℂ (period ∘ P) a := by
  have hp := analyticAt_fst.comp h
  have ht := analyticAt_snd.comp hp
  exact (analyticAt_fst.comp hp).prod (((analyticAt_fst.comp ht).prod analyticAt_const).prod (analyticAt_snd.comp ht))

theorem analytic_form (r : Fin k → Fin k) (h : AnalyticAt ℂ P a) : AnalyticAt ℂ (form r ∘ P) a := by
  have ht := analyticAt_snd.comp (analyticAt_fst.comp h)
  have hu (i) : AnalyticAt ℂ (fun t => scale (P t) i) a :=
    analyticAt_pi_iff.mp (analyticAt_fst.comp (analyticAt_snd.comp ht)) i
  have hv (i) : AnalyticAt ℂ (fun t => scaled (P t) i) a :=
    ((hu i).mul (analyticAt_pi_iff.mp (analyticAt_fst.comp ht) i)).add
      (analyticAt_const.mul (analyticAt_const.sub (hu i)))
  have hw (i j) : AnalyticAt ℂ (fun t => entry (P t).2 i j) a := analyticAt_pi_iff.mp (analyticAt_snd.comp h) _
  refine analyticAt_pi_iff.mpr fun i => ?_
  exact ((((hw i 0).mul (hv (r i))).add ((hw i 1).mul (hu (r i)))).mul (hv i)).sub
    ((((hw i 2).mul (hv (r i))).add ((hw i 3).mul (hu (r i)))).mul (hu i))

theorem analytic_pack (n : Fin k → ℕ) (x : Vec (power k).n × Vec k × Vec (k*4)) :
    AnalyticAt ℂ (fun y : Vec (power k).n × Vec k × Vec (k*4) => pack y.1 n y.2.1 y.2.2) x :=
  (analyticAt_fst.prod (((analyticAt_fst.comp analyticAt_snd).sub analyticAt_const).prod
    analyticAt_const)).prod (analyticAt_snd.comp analyticAt_snd)

end
end ZilberPink.Legendre.HeckeExcess.RelationBox

/-! ## Counting isolated optimal coordinates with mixed period relations -/

namespace ZilberPink.Legendre.HeckeExcess.RelationBox
open Set Filter Coordinates HorizontalDimension TriangleCusp CuspBox ComplexGerms
open scoped Topology
noncomputable section

variable {k r d : ℕ} {T : RatioChart (power k) k} {Y : Subvariety (power k).X}
    {F D : Finset (PrimeChart.Pol (power k).n)}

def sample (T : RatioChart (power k) k) (Y : Subvariety (power k).X) (l : Fin k → Fin k) : Set (Data k) :=
  {p | ∃ (n : Fin k → ℕ) (x : (power k).X), T.valid js x ∧
    point x ∈ optima (joint k).V.data.e (inside (Y : Set (power k).X)) ∧
    (power k).M.chart T.j x = p.1.1 ∧ (period p).2.2 = controls n ∧
    (∀ i, 0 < (CuspBox.first n (period p) i).im ∧ Delta.J (CuspBox.first n (period p) i) + 768 = js i x) ∧
    form l p = 0 ∧ ∃ S R, GoodClasses x S R l ∧ HeckeSimple S (CuspBox.first n (period p)) p.2}

private theorem immersive {P : Vec r → Data k} {Q : Data k → Vec r}
    (hQ : ∀ x, AnalyticAt ℂ Q x) (hrec : Function.LeftInverse Q P)
    {g : Vec d → Vec r} (hi : Function.Injective (fderiv ℂ g 0))
    {n : Fin k → ℕ} {v : Vec d → Vec (power k).n}
    (hv : AnalyticAt ℂ v 0) (hP : AnalyticAt ℂ (P ∘ g) 0)
    (he : ∀ᶠ t in 𝓝 0, v t = (P (g t)).1.1 ∧ (period (P (g t))).2.2 = controls n) :
    Function.Injective (fderiv ℂ (fun t => (v t, CuspBox.first n (period (P (g t))), (P (g t)).2)) 0) := by
  let h := fun t => (v t, CuspBox.first n (period (P (g t))), (P (g t)).2)
  let A := fun u : Vec (power k).n × Vec k × Vec (k*4) => Q (pack u.1 n u.2.1 u.2.2)
  have hh : AnalyticAt ℂ h 0 := hv.prod ((analytic_first n (analytic_period hP)).prod (analyticAt_snd.comp hP))
  have ha : AnalyticAt ℂ A (h 0) := (hQ _).comp (analytic_pack n _)
  have hg : g =ᶠ[𝓝 0] A ∘ h := by
    filter_upwards [he] with t ht
    change g t = Q (pack (v t) n (CuspBox.first n (period (P (g t)))) ((P (g t)).2))
    rw [ht.1, unpack ht.2, hrec]
  have H := (ha.differentiableAt.hasFDerivAt.comp _ hh.differentiableAt.hasFDerivAt).congr_of_eventuallyEq hg
  intro i j heq
  apply hi
  rw [H.fderiv]
  exact congrArg (fderiv ℂ A (h 0)) heq

private theorem rank (l : Fin k → Fin k) (h : MemberForms T Y F D)
    {P : Vec r → Data k} {Q : Data k → Vec r}
    (hP : ∀ t, AnalyticAt ℂ P t) (hQ : ∀ x, AnalyticAt ℂ Q x) (hrec : Function.LeftInverse Q P)
    (hz : ∀ i, ‖nome (period (P 0)) i‖ < 1) :
    FiberRank (P ⁻¹' sample T Y l) ((period ∘ P) ⁻¹' CuspBox.locus T F ∩ {u | form l (P u) = 0})
      (fun u => (P u).1.1) (fun u => (P u).2) (fun u => CuspBox.parameter (period (P u))) := by
  refine ⟨?_,(analytic_locus (analytic_period (hP 0)) hz).inter
    (ZerosAt.finiteDimensional (analytic_form l (hP 0))),
    analyticAt_fst.comp (analyticAt_fst.comp (hP 0)),analyticAt_snd.comp (hP 0),
    analytic_parameter (analytic_period (hP 0)),?_⟩
  · rintro u ⟨n,x,hx,ho,he,hn,hm,hf,_⟩
    exact ⟨sample_sub h ⟨n,x,hx,ho,he,hn,hm⟩,hf⟩
  rintro d q g hg ⟨n,x,hx,ho,he,hn,hm,_,S,R,hgood,hsi⟩ hl hi hp hd hq
  have hPg : AnalyticAt ℂ (P ∘ g) 0 := (hP _).comp hg
  have hpar : ∀ᶠ t in 𝓝 0, (period (P (g t))).2.2 = controls n :=
    hp.mono fun _ ht => (param_eq ht).trans hn
  obtain ⟨a,ha,ha₀,heq⟩ := lift_sample h (analytic_period hPg) (ho.1 (mem_singleton _)) hx he
    (fun i => (hm i).1) hpar (hl.mono fun _ ht => ht.1)
  have hj : (power k).M.rep (a 0) T.j ≠ 0 := ha₀.symm ▸ hx.1
  have hd' := immersive hQ hrec hi (ha.analytic_chart hj) hPg
    (heq.and hpar |>.mono fun _ ht => ⟨ht.1.2.1, ht.2⟩)
  have he' : ∀ᶠ t in 𝓝 0, HeckeEquation l (CuspBox.first n (period (P (g t)))) (P (g t)).2 :=
    (hpar.and hl).mono fun _ ht => (form_iff ht.1 l).mp ht.2.2
  have hc := mixed_germ (Y := Y) ha (analytic_first n (analytic_period hPg)) (analyticAt_snd.comp hPg)
    he' hsi hd (ha₀.symm ▸ hgood) (ha₀.symm ▸ ho) (heq.mono fun _ ht => ht.1)
    (heq.mono fun _ ht => ht.2.2) hj hd' hq
  filter_upwards [hc,heq] with t ht hv
  exact hv.2.1.symm.trans ((congrArg ((power k).M.chart T.j) (ht.trans ha₀)).trans he)

theorem count_at (T : RatioChart (power k) k) (Y : Subvariety (power k).X) (l : Fin k → Fin k)
    {z : Data k} (hz : ∀ i, ‖nome (period z) i‖ < 1) (m : ℕ) :
    ∃ U ∈ 𝓝 z, ∃ B : ℝ, 1 ≤ B ∧ ∀ H ≥ B, ∀ {I : Type} (x : I → Data k) (E : Finset I),
      (∀ i∈E, x i ∈ sample T Y l ∩ U) → Cuts.Single (fun i => CuspBox.parameter (period (x i))) E →
      (∀ i∈E, BoundedRatios (x i).2 (H^m)) → InjOn (fun i => (x i).1.1) E →
      (E.card : ℝ) ≤ B * H^(Cuts.cost (k*4)) := by
  let e := (Module.finBasis ℂ (Data k)).equivFun.toContinuousLinearEquiv
  let P := fun t => z + e.symm t
  let Q := fun y => e (y - z)
  have hP t : AnalyticAt ℂ P t := analyticAt_const.add (e.symm.toContinuousLinearMap.analyticAt _)
  have hQ y : AnalyticAt ℂ Q y := (e.toContinuousLinearMap.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  have hrec : Function.LeftInverse Q P := fun t => by simp [P,Q]
  have hrec' y : P (Q y) = y := by simp [P,Q]
  obtain ⟨F,D,h⟩ := member_equations Y
  have hr := rank (T := T) (Y := Y) (F := F) (D := D) l (h T.j) hP hQ hrec (by simpa [P] using hz)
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
end ZilberPink.Legendre.HeckeExcess.RelationBox
