import ZilberPink.LocalBranchJets

/-!
# Jacobian minors as one holomorphic order test

Allow both the target projection and the transverse source directions
to vary. Scaling these two maps contributes twice the minor size to
the order of a diagonal line.
-/

namespace ZilberPink.ComplexGerms.LocalBranch

open Coordinates Filter Function
open scoped Topology
noncomputable section

variable {d k n u : ℕ}

abbrev Directions (d n k : ℕ) := ((Vec n →L[ℂ] Vec k) × (Vec k →L[ℂ] Vec d)) × Vec d

def det (P : Vec k →L[ℂ] Vec k) : ℂ := LinearMap.det P.toLinearMap

theorem det_ne {P : Vec k →L[ℂ] Vec k} : det P ≠ 0 ↔ Injective P := by
  unfold det
  rw [ne_eq,LinearMap.det_eq_zero_iff_ker_ne_bot,not_not,LinearMap.ker_eq_bot]
  rfl

theorem analytic_det (P : Vec k →L[ℂ] Vec k) : AnalyticAt ℂ det P := by
  unfold det
  simp_rw [← LinearMap.det_toMatrix',Matrix.det_apply']
  refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => ?_)
  let u : Vec k := Pi.single i (1:ℂ)
  let D := (ContinuousLinearMap.proj (σ i)).comp (ContinuousLinearMap.apply ℂ (Vec k) (u : Vec k))
  exact D.analyticAt _

theorem analytic_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E}
    {f : E → Vec n →L[ℂ] Vec k} {g : E → Vec d →L[ℂ] Vec n} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun u => (f u).comp (g u)) x :=
  ((ContinuousLinearMap.compL ℂ (Vec d) (Vec n) (Vec k)).analyticAt_bilinear _).comp (hf.prod hg)

def minor (f : Vec d → Vec n) (x : Vec d) (t : Directions d n k) : ℂ :=
  det ((t.1.1.comp (fderiv ℂ f (x+t.2))).comp t.1.2)

def Thick (k m : ℕ) (f : Vec d → Vec n) (x : Vec d) : Prop :=
  Deep (2*k+m) (minor (k := k) f x)

theorem analytic_minor {f : Vec d → Vec n} {x : Vec d} (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (minor (k := k) f x) 0 := by
  have h : AnalyticAt ℂ (fun t : Directions d n k => x+t.2) 0 := analyticAt_const.add analyticAt_snd
  have h' := analytic_comp (analytic_comp (analyticAt_fst.comp analyticAt_fst)
    (hf.fderiv.comp_of_eq h (add_zero x))) (analyticAt_snd.comp analyticAt_fst)
  exact (analytic_det _).comp h'

def along (f : Vec d → Vec n) (x : Vec d) (P : Vec n →L[ℂ] Vec k) (A : Vec k →L[ℂ] Vec d) (v : Vec d) (z : ℂ) :=
  det ((P.comp (fderiv ℂ f (x+z • v))).comp A)

theorem along_scale (f : Vec d → Vec n) (x : Vec d) (P : Vec n →L[ℂ] Vec k) (A : Vec k →L[ℂ] Vec d) (v : Vec d) (z : ℂ) :
    minor f x (z • ((P,A),v)) = z^(2*k) * along f x P A v z := by
  let D := fderiv ℂ f (x+z • v)
  have he : (((z • P).comp D).comp (z • A)).toLinearMap = z^2 • ((P.comp D).comp A).toLinearMap := by
    ext y : 1
    simp [pow_two,smul_smul]
  change det (((z • P).comp D).comp (z • A)) = z^(2*k) * det ((P.comp D).comp A)
  simp only [det,he,LinearMap.det_smul,Module.finrank_pi,Fintype.card_fin,pow_mul]

end
end ZilberPink.ComplexGerms.LocalBranch
