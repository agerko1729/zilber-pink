import ZilberPink.HeckeDriveDense
import ZilberPink.DisjointCuspSheet
import ZilberPink.GenericRootProduct
import ZilberPink.RelativePuncturesNormalize
import ZilberPink.RelationLift

/-!
# Holomorphic periods for all the roots of a family

A nonzero polynomial relation over the modular coordinates
gives a finite list of possible output periods on some
nonempty open set. Repeated roots and constant critical
values of the modular function are allowed.
-/

namespace ZilberPink.Legendre.HeckeLift

open Set Function Filter Coordinates HeckeDrive
open scoped Topology
noncomputable section

theorem analytic_value {z : ℂ} (h : 0 < z.im) : AnalyticAt ℂ value z :=
  (Delta.modular_J.analytic z h).add analyticAt_const

theorem exists_value (a : ℂ) : ∃ z : ℂ, 0 < z.im ∧ value z = a := by
  obtain ⟨x,hx,hy,he⟩ := exists_jInvariant a
  have ht : x ∈ (Patch.pick x).region := Patch.covers hx hy
  exact ⟨_,(Patch.pick x).positive_value ht,(Delta.J_patch _ ht).trans he⟩

def upper (k : ℕ) : Set (Vec k) := {x | ∀ i, 0 < (x i).im}

theorem isOpen_upper (k : ℕ) : IsOpen (upper k) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  exact eventually_all.mpr fun i => (Complex.continuous_im.comp (continuous_apply i)).continuousAt.eventually
    (lt_mem_nhds (hx i))

def modular {k : ℕ} (u : Vec k) : Vec k := value ∘ u

theorem analytic_modular (k : ℕ) : AnalyticOnNhd ℂ modular (upper k) :=
  fun x hx => analyticAt_pi_iff.mpr (fun i => (analytic_value (hx i)).comp (f:=fun y : Vec k => y i) (x:=x)
    (analyticAt_pi_iff.mp analyticAt_id i))

theorem exists_modular {k : ℕ} (y : Vec k) : ∃ u ∈ upper k, modular u = y := by
  choose z hz he using fun i => exists_value (y i)
  exact ⟨z,hz,funext he⟩

theorem lift_modular {k m : ℕ} {W : Set (Vec k)} (ho : IsOpen W) (hne : W.Nonempty)
    {f : Vec k → Vec m} (ha : AnalyticOnNhd ℂ f W) :
    ∃ t ∈ W, ∃ g : Vec k → Vec m, AnalyticAt ℂ g t ∧ ∀ᶠ s in 𝓝 t, g s ∈ upper m ∧ modular (g s) = f s := by
  let F := fun (_ : Unit) (u : Vec k × Vec m) => modular u.2 - f u.1
  have hf : ∀ i, AnalyticOnNhd ℂ (F i) (W ×ˢ upper m) := fun _ _ hx =>
    ((analytic_modular _ _ hx.2).comp analyticAt_snd).sub ((ha _ hx.1).comp analyticAt_fst)
  have he (t : Vec k) (_ht : t ∈ W) : ∃ i, ∃ u ∈ upper m, F i (t,u) = 0 := by
    obtain ⟨u,hu,h⟩ := exists_modular (f t)
    exact ⟨(),u,hu,sub_eq_zero.mpr h⟩
  obtain ⟨t,ht,_,g,hg,hg'⟩ := lift_analytic_relation (d := fun _ : Unit => m) ho hne (fun _ => isOpen_upper m) hf he
  exact ⟨t,ht,g,hg,hg'.mono fun _ h => ⟨h.1,sub_eq_zero.mp h.2⟩⟩

open MvPolynomial RootElimination ComplexGerms
variable {k : ℕ} {p : Polynomial (PrimeChart.Pol k)}

theorem exists_modular_roots (hp : p ≠ 0) :
    ∃ x ∈ upper k, ∃ (m : ℕ) (f : Vec k → Vec m), AnalyticAt ℂ f x ∧ ∀ᶠ y in 𝓝 x, f y ∈ upper m ∧
      ∀ z : ℂ, p.eval₂ (eval (modular y)) z = 0 → ∃ i, value (f y i) = z := by
  classical
  let a := fun y => eval (modular y) p.leadingCoeff
  obtain ⟨x,hx,hx'⟩ : ∃ x ∈ upper k, a x ≠ 0 := by
    by_contra! he
    apply Polynomial.leadingCoeff_ne_zero.mpr hp
    apply MvPolynomial.funext
    intro t
    obtain ⟨u,hu,rfl⟩ := exists_modular t
    exact (he u hu).trans (map_zero _).symm
  have ha : AnalyticOnNhd ℂ a (upper k) :=
    fun _ h => AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp (analytic_modular _ _ h)) _
  let P := p.integralNormalization
  let q := fun y => P.map (eval (modular y))
  have hm : P.Monic := Polynomial.monic_integralNormalization hp
  have hq (y) : (q y).Monic ∧ (q y).natDegree = P.natDegree :=
    ⟨hm.map _,hm.natDegree_map _⟩
  have hq' (j) : AnalyticAt ℂ (fun y => (q y).coeff j) x := by
    simp only [q,Polynomial.coeff_map]
    exact AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp (analytic_modular _ _ hx)) _
  let Q : Set Empty → Prop := fun _ => True
  let r : Empty → Vec k → Polynomial ℂ := fun _ _ => 0
  let L := fun y => rootSet Q (q y) (fun i => r i y)
  have hg := generic_branches (n := 0) (q := r) (Eventually.of_forall hq) (fun i => isEmptyElim i)
    hq' (fun i => isEmptyElim i) Q
  have hu : ∀ᶠ y in 𝓝 x, y ∈ upper k ∧ a y ≠ 0 :=
    ((isOpen_upper k).eventually_mem hx).and ((ha _ hx).continuousAt.eventually_ne hx')
  obtain ⟨y,⟨hy,hy'⟩,g,hg₀,hg'⟩ := ((hu.filter_mono generic_le_nhds).and hg).exists
  let e := Fintype.equivFin ↥(L y)
  let G (y : Vec k) := fun i => g (e.symm i) y / a y
  have hG : AnalyticAt ℂ G y := analyticAt_pi_iff.mpr fun i => (hg₀ _).1.div (ha _ hy) hy'
  have ht : ∀ᶠ t in 𝓝 y, t ∈ upper k ∧ AnalyticAt ℂ G t ∧
      ∀ z : ℂ, p.eval₂ (eval (modular t)) z = 0 → ∃ i, G t i = z := by
    filter_upwards [(isOpen_upper k).mem_nhds hy,(ha _ hy).continuousAt.eventually_ne hy',hG.eventually_analyticAt,hg']
      with t ht hh hA hB
    refine ⟨ht,hA,fun z hz => ?_⟩
    have he : (q t).eval (a t * z) = 0 := by
      rw [show q t = P.map (eval (modular t)) from rfl,Polynomial.eval_map]
      exact Classical.byContradiction fun hn => (PathCover.PolynomialOpen.normalize_eval_iff _ z hh).mp hn hz
    have hL : a t * z ∈ L t := (mem_rootSet (hq t).1.ne_zero).mpr ⟨he,trivial⟩
    change _ ∧ L t = _ at hB
    rw [hB.2] at hL
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hL
    exact ⟨e j,by simp [G,hj,hh]⟩
  obtain ⟨W,hW,ho,hyW⟩ := mem_nhds_iff.mp ht
  obtain ⟨t,ht,f,hf,hf'⟩ := lift_modular ho ⟨y,hyW⟩ (fun _ h => (hW h).2.1)
  refine ⟨t,(hW ht).1,_,f,hf,?_⟩
  filter_upwards [ho.mem_nhds ht,hf'] with u hu he
  refine ⟨he.1,fun z hz => ?_⟩
  obtain ⟨j,hj⟩ := (hW hu).2.2 _ hz
  exact ⟨j,(congrFun he.2 _).trans hj⟩

end
end ZilberPink.Legendre.HeckeLift
