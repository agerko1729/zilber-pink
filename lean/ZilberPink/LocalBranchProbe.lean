import ZilberPink.LocalBranchLift

/-! # Holomorphic factorizations and the displacement in a transverse slice -/

namespace ZilberPink.ComplexGerms.LocalBranch

open Coordinates Filter Function
open scoped Topology
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {d k : ℕ} (φ : Vec d → Vec k) (δ : Vec k →L[ℂ] Vec d) (b : Vec d)

def FactorsAt (f : Vec d → E) (x : Vec d) : Prop :=
  ∃ g : Vec k → E, AnalyticAt ℂ g (φ x) ∧ f =ᶠ[𝓝 x] g ∘ φ

def path (t : (Vec d × Vec k) × ℂ) : Vec d × Vec k := (t.1.1 + t.2 • b,t.1.2)

theorem path_analytic (t : (Vec d × Vec k) × ℂ) : AnalyticAt ℂ (path b) t :=
  ((analyticAt_fst.comp analyticAt_fst).add (analyticAt_snd.smul analyticAt_const)).prod (analyticAt_snd.comp analyticAt_fst)

def probe (f : Vec d → E) := f ∘ shift φ δ ∘ path b

def fetch (g : Vec k → E) (t : (Vec d × Vec k) × ℂ) := g (φ (path b t).1 + t.1.2)

variable {φ δ b} {x : Vec d} {f : Vec d → E} {g : Vec k → E} {z : ℂ}

theorem analytic_probe (hφ : AnalyticAt ℂ φ (x+z • b)) (hf : AnalyticAt ℂ f (x+z • b))
    (hi : Injective ((fderiv ℂ φ (x+z • b)).comp δ)) :
    AnalyticAt ℂ (probe φ δ b f) ((x,0),z) := by
  obtain ⟨ha,h₀,_⟩ := regular_shift φ δ hφ hi
  exact (hf.comp_of_eq ha h₀).comp_of_eq (path_analytic b _) rfl

theorem analytic_fetch (hφ : AnalyticAt ℂ φ x) (hg : AnalyticAt ℂ g (φ x)) :
    AnalyticAt ℂ (fetch φ b g) ((x,0),0) := by
  have he : AnalyticAt ℂ (fun t : (Vec d × Vec k) × ℂ => φ (path b t).1 + t.1.2) ((x,0),0) :=
    (hφ.comp_of_eq (analyticAt_fst.comp (path_analytic b _)) (by simp [path])).add (analyticAt_snd.comp analyticAt_fst)
  exact hg.comp_of_eq he (by simp [path])

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem agreement (hφ : AnalyticAt ℂ φ (x+z • b)) (hi : Injective ((fderiv ℂ φ (x+z • b)).comp δ))
    (he : f =ᶠ[𝓝 (x+z • b)] g ∘ φ) : probe φ δ b f =ᶠ[𝓝 ((x,0),z)] fetch φ b g := by
  obtain ⟨ha,h₀,hh⟩ := regular_shift φ δ hφ hi
  have hp : Tendsto (path b) (𝓝 ((x,(0:Vec k)),z)) (𝓝 (x+z • b,0)) := (path_analytic b _).continuousAt
  have ht : Tendsto (shift φ δ) (𝓝 (x+z • b,0)) (𝓝 (x+z • b)) := by
    simpa only [h₀] using ha.continuousAt.tendsto
  filter_upwards [(ht.comp hp).eventually he,hp.eventually hh] with t he hh
  exact he.trans (congrArg g hh)

end
end ZilberPink.ComplexGerms.LocalBranch
