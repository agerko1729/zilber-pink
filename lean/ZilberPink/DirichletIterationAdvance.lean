import ZilberPink.DirichletIterationOps
import ZilberPink.DirichletIterationFour

/-!
# Shifts of the parameter along the edges of a mesh
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Function Filter Set
open scoped Topology ContDiff
noncomputable section

def advance (t d : ℂ) (v : Point) : Point := (t+v.1.re • d,v.2)

def travel (d : ℂ) : Point →L[ℝ] Point :=
  ((Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).smulRight d).prod (ContinuousLinearMap.snd ℝ ℂ ℂ)

theorem advance_smooth (t d : ℂ) : ContDiff ℝ ∞ (advance t d) :=
  (contDiff_const.add ((Complex.reCLM.contDiff.comp contDiff_fst).smul contDiff_const)).prodMk contDiff_snd

theorem advance_add (t d : ℂ) (y p : Point) :
    advance t d (y+p) = travel d y + advance t d p := by
  apply Prod.ext
  · change t + (y.1+p.1).re • d = y.1.re • d + (t+p.1.re • d)
    rw [Complex.add_re,add_smul]
    abel
  rfl

def InBand (V : Set ℂ) (c t : ℂ) (s : ℝ) : Prop :=
  |s| < 1 ∧ Small c s ∧ t ∈ V ∧ ∀ i, t+s • direction i ∈ V

theorem inBand_near {U : Set ℂ} (ho : IsOpen U) {c t : ℂ} {s : ℝ} (h : InBand U c t s) :
    ∀ᶠ x in 𝓝 s, InBand U c t x := by
  have he : ∀ i, ∀ᶠ x in 𝓝 s, t+x • direction i ∈ U := by
    intro i
    exact (show Continuous (fun x : ℝ => t+x • direction i) by fun_prop).continuousAt.tendsto.eventually
      (ho.eventually_mem (h.2.2.2 i))
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds h.1),
    ((continuous_id.mul_const c.re).abs.continuousAt).eventually (gt_mem_nhds h.2.1.1),
    ((continuous_id.mul_const c.im).abs.continuousAt).eventually (gt_mem_nhds h.2.1.2),
    eventually_all.mpr he] with y hy h₁ h₂ h₃
  exact ⟨hy,⟨h₁,h₂⟩,h.2.2.1,h₃⟩

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : Type} {A : α → Point → F} {t : α → ℂ} {v : α → Point}

theorem BoundedJets.advanced {d : ℂ}
    (h : BoundedJets (fun i p => A i (p + advance (t i) d (v i))) 0) :
    BoundedJets (fun i p => A i (advance (t i) d (p+v i))) 0 :=
  (h.linear (travel d) (map_zero _)).congr fun i => .of_forall fun y => congrArg (A i) (advance_add _ _ y _)

theorem BoundedJets.lengths (hv : ∀ i, |(v i).1.re| < 1) :
    BoundedJets (fun i y => (y+v i).1.re) 0 := by
  let f : ℝ → ℝ := id
  have hh := BoundedJets.compact (isCompact_Icc (a := (-1:ℝ)) (b := 1))
    (f := f) (fun _ _ => .of_forall fun _ => contDiffAt_id)
  let j := fun i => (⟨(v i).1.re,abs_le.mp (hv i).le⟩ : Icc (-1:ℝ) 1)
  exact (hh.select j).linear (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) (map_zero _)

end
end ZilberPink.Energy.Dirichlet.Weighted
