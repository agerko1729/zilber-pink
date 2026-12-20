import ZilberPink.SpinGraphPencil
import ZilberPink.SpinSquareLocal
import ZilberPink.SpinLiftLattice
import ZilberPink.CMHeightMarking

/-!
# Coordinates of a holomorphic highest ray
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function
noncomputable section

open AffineLine Filter PlaneVariation
open scoped Topology Matrix.Norms.Frobenius

variable {P : Finset ℂ} {V : Variation (model P) 3} {A : ℂ → Mat 3}
    (C : Realization V A) (i : Space P) (j : Fin 3) (e : RationalChange 3)

def ray (t : ℂ) : Vec 3 := e.l.mulVec (((C.C i t)⁻¹).col j)

def raySlope (t : ℂ) : ℂ := ray C i j e t 1 / ray C i j e t 2

theorem analytic_ray (k : Fin 3) : AnalyticAt ℂ (fun t => ray C i j e t k) (coord i) := by
  have ha := Infinitesimal.analytic_inv_family (FlatForm.analytic_frame C i) (C.det i)
  change AnalyticAt ℂ (fun t => ∑ l, e.l k l * ((C.C i t)⁻¹) l j) _
  apply Finset.analyticAt_fun_sum
  exact fun l _ => analyticAt_const.mul (LogDegree.analytic_entry ha l j)

theorem ray_change (f : RationalChange 2) (t : ℂ) :
    ray C i j (squareChange f * e) t = (sym f.l).mulVec (ray C i j e t) := by
  unfold ray
  rw [mulVec_mulVec]
  rfl

theorem conic_ray (h : FlatForm.Adapted C (fun _ => 1)) (hw : V.weight = 0)
    (hs : Shape V.label) (hj : V.label j = 1) (he : SplitForm (e.pushPairing (V.Q i))) :
    ∀ᶠ t in 𝓝 (coord i), line P t ∈ V.patch i ∧ Conic (ray C i j e t) ∧
      axis (raySlope C i j e t) ∈ piece V.label (e.l * V.H i (line P t)) 1 := by
  filter_upwards [h.flat_steps i,C.equation_near i] with t ht hd
  let F := (C.C i t)⁻¹
  have hn : F.det ≠ 0 := by
    rw [show F = (C.C i t)⁻¹ from rfl,det_nonsing_inv,Ring.inverse_eq_inv]
    exact inv_ne_zero hd.1
  have hu : F.col j ≠ 0 := fun he => hn (det_eq_zero_of_column_eq_zero j fun k => congrFun he k)
  let v := ray C i j e t
  have hv : v ≠ 0 := by
    intro hh
    have h' := congrArg e.v.mulVec hh
    simp only [v,ray,mulVec_mulVec,e.vl,one_mulVec,mulVec_zero] at h'
    exact hu h'
  have h₁ : v ∈ step V.label (e.l * V.H i (line P t)) (V.label j) := by
    rw [show step V.label (e.l * V.H i (line P t)) (V.label j) = e.l.mulVec ''
      step V.label (V.H i (line P t)) (V.label j) from columnSpace_mul ..,←ht.2,FlatForm.flat,mul_one]
    exact ⟨_,column_mem_step _ _ j,rfl⟩
  have hp := he.top (e.polarized_pushPairing (V.polarized _ _ ht.1))
    (by rw [hw,hj];decide) (fun k => (hs.hi k).trans_eq hj.symm) h₁ hv
  refine ⟨ht.1,hp,?_⟩
  have hh := (stepSpace V.label (e.l * V.H i (line P t)) (V.label j)).smul_mem (v 2)⁻¹ h₁
  have he' : (v 2)⁻¹ • v = axis (raySlope C i j e t) := by
    conv_lhs => rhs;rw [hp.axis]
    rw [smul_smul,inv_mul_cancel₀ hp.2.1,one_smul]
    rfl
  rw [he',hj] at hh
  obtain ⟨u,hu',he''⟩ := hh
  exact ⟨u,fun k hk => hu' k (fun h' => hk (le_antisymm (hs.hi k) h')),he''⟩

end
end ZilberPink.Fuchsian.SpinSquare
