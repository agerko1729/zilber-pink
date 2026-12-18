import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import ZilberPink.Base

/-!
# Regularity of a complex curve germ

A system of holomorphic equations with tangent kernel of
dimension at most one puts the germ in a holomorphic graph
with one parameter. A nonconstant analytic plot in the germ
fills this graph locally by the open mapping theorem.
-/

namespace ZilberPink.ComplexGerms

open Coordinates Filter Module Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Set E} {x : E}

/-- Local holomorphic parametrization with inverse coordinates
extending holomorphically to a neighborhood in the ambient space. -/
def RegularAt (S : Set E) (x : E) (k : ℕ) : Prop :=
  ∃ (ψ : Vec k → E) (q : E → Vec k), AnalyticAt ℂ ψ 0 ∧ AnalyticAt ℂ q x ∧ ψ 0 = x ∧
    (∀ᶠ t in 𝓝 0, ψ t ∈ S ∧ q (ψ t) = t) ∧ ∀ᶠ y in 𝓝 x, y ∈ S → ψ (q y) = y

theorem regularAt_zero (hx : x ∈ S) (hi : ∀ᶠ y in 𝓝 x, y ∈ S → y = x) : RegularAt S x 0 :=
  ⟨fun _ => x, fun _ => 0, analyticAt_const, analyticAt_const, rfl,
    .of_forall fun _ => ⟨hx, Subsingleton.elim _ _⟩, hi.mono fun _ h hy => (h hy).symm⟩

variable [FiniteDimensional ℂ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] {g : E → F}

/-- Locally recover a point in the central fiber from one scalar.
No constancy of rank near the center is required. -/
private theorem scalar_recovery (hg : AnalyticAt ℂ g x)
    (hk : finrank ℂ (fderiv ℂ g x).toLinearMap.ker ≤ 1) :
    ∃ (ψ : ℂ → E) (q : E → ℂ), AnalyticAt ℂ ψ 0 ∧ AnalyticAt ℂ q x ∧
      ψ 0 = x ∧ q x = 0 ∧ ∀ᶠ y in 𝓝 x, g y = g x → ψ (q y) = y := by
  letI := FiniteDimensional.complete ℂ E
  let D := fderiv ℂ g x
  let K := D.toLinearMap.ker
  have hdim : finrank ℂ K ≤ finrank ℂ ℂ := by rwa [finrank_self]
  obtain ⟨P, hP⟩ := finrank_le_iff_exists_linearMap.mp hdim
  let Q := LinearMap.toContinuousLinearMap (P.comp K.subtype.leftInverse)
  let T := D.prod Q
  have hi : T.toLinearMap.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have hv' : v ∈ K := congrArg Prod.fst hv
    have hp : P (K.subtype.leftInverse v) = 0 := congrArg Prod.snd hv
    have he : K.subtype.leftInverse v = ⟨v, hv'⟩ :=
      LinearMap.leftInverse_apply_of_inj K.ker_subtype ⟨v, hv'⟩
    rw [he] at hp
    exact congrArg Subtype.val (hP (hp.trans (map_zero P).symm))
  let A := LinearMap.toContinuousLinearMap T.toLinearMap.leftInverse
  let J := fun y => A (g y, Q y)
  let e := ContinuousLinearEquiv.refl ℂ E
  have he : A.comp T = e.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun v => LinearMap.leftInverse_apply_of_inj hi v
  have hJ : AnalyticAt ℂ J x := (A.analyticAt _).comp (hg.prod (Q.analyticAt x))
  have hd : HasStrictFDerivAt J e.toContinuousLinearMap x := by
    rw [← he]
    exact A.hasStrictFDerivAt.comp x (hg.hasStrictFDerivAt.prodMk Q.hasStrictFDerivAt)
  let L := hd.localInverse J e x
  have hL : AnalyticAt ℂ L (J x) :=
    (hd.toOpenPartialHomeomorph J).analyticAt_symm' hd.mem_toOpenPartialHomeomorph_source
      hJ hd.hasFDerivAt.fderiv
  let a := fun z : ℂ => A (g x, Q x + z)
  have ha : AnalyticAt ℂ a 0 :=
    (A.analyticAt _).comp (analyticAt_const.prod (analyticAt_const.add analyticAt_id))
  have h₀ : a 0 = J x := by simp only [a, J, add_zero]
  refine ⟨L ∘ a, fun y => Q y - Q x, hL.comp_of_eq ha h₀, (Q.analyticAt x).sub analyticAt_const,
    (congrArg L h₀).trans hd.localInverse_apply_image, sub_self _, ?_⟩
  filter_upwards [hd.eventually_left_inverse] with y hy hf
  change L (A (g x, Q x + (Q y - Q x))) = y
  rw [add_sub_cancel, ← hf]
  exact hy

/-- A varying plot fills a one-dimensional germ cut out inside
the level set of an analytic map with kernel of dimension at
most one. The plot need not have nonzero differential at zero. -/
theorem regularAt_one {d : ℕ} {f : Vec d → E} (hg : AnalyticAt ℂ g x)
    (hS : ∀ᶠ y in 𝓝 x, y ∈ S → g y = g x) (hk : finrank ℂ (fderiv ℂ g x).toLinearMap.ker ≤ 1)
    (hf : AnalyticAt ℂ f 0) (h₀ : f 0 = x) (hs : ∀ᶠ t in 𝓝 0, f t ∈ S)
    (hn : ∃ᶠ t in 𝓝 0, f t ≠ x) : RegularAt S x 1 := by
  obtain ⟨ψ, q, hψ, hq, hψ₀, hq₀, he⟩ := scalar_recovery hg hk
  have hr : ∀ᶠ y in 𝓝 x, y ∈ S → ψ (q y) = y :=
    (he.and hS).mono fun _ h hy => h.1 (h.2 hy)
  have ht : Tendsto f (𝓝 0) (𝓝 x) := by simpa only [h₀] using hf.continuousAt.tendsto
  have hrec : ∀ᶠ t in 𝓝 0, ψ (q (f t)) = f t := hs.mp (ht.eventually hr)
  have hqf : AnalyticAt ℂ (q ∘ f) 0 := hq.comp_of_eq hf h₀
  have hqf₀ : (q ∘ f) 0 = 0 := (congrArg q h₀).trans hq₀
  have hopen : 𝓝 (0 : ℂ) ≤ map (q ∘ f) (𝓝 0) := by
    rcases hqf.eventually_constant_or_nhds_le_map_nhds with h | h
    · obtain ⟨t, ht', hval, heq⟩ := (hn.and_eventually (hrec.and h)).exists
      have hz : q (f t) = 0 := heq.trans hqf₀
      exact (ht' (hval.symm.trans ((congrArg ψ hz).trans hψ₀))).elim
    · rwa [hqf₀] at h
  have hval : ∀ᶠ z in 𝓝 (0 : ℂ), ψ z ∈ S ∧ q (ψ z) = z := by
    apply hopen
    change ∀ᶠ t in 𝓝 0, ψ (q (f t)) ∈ S ∧ q (ψ (q (f t))) = q (f t)
    filter_upwards [hrec, hs] with t ht' hs'
    rw [ht']
    exact ⟨hs', rfl⟩
  let p : Vec 1 →L[ℂ] ℂ := ContinuousLinearMap.proj 0
  let Q : E → Vec 1 := fun y _ => q y
  have hQ : AnalyticAt ℂ Q x := analyticAt_pi_iff.mpr fun _ => hq
  refine ⟨ψ ∘ p, Q, hψ.comp_of_eq (p.analyticAt _) rfl, hQ, hψ₀, ?_, hr⟩
  filter_upwards [(p.continuous.tendsto 0).eventually hval] with t ht'
  exact ⟨ht'.1, funext fun i => ht'.2.trans (congrArg t (Subsingleton.elim 0 i))⟩

end ZilberPink.ComplexGerms
