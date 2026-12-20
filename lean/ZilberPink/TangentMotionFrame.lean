import ZilberPink.TangentMotionKernel

/-!
# All initial-frame velocities are available over a prescribed coefficient velocity
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}

open FrameTuple FreeCoordinates
variable {h n q : ℕ} {p : Vec (h+r*r)} {C : Specialization.Chart p n}
    {w : Vec h → Space d l} {v : Vec h → Fin l → ℂ} {x : punctured P}

namespace Filtered

open ArithmeticKernel
local notation "k₀" => algebraicClosure ℚ ℂ
variable {a : Fin r → ℤ} {u : ℤ} {e : ℕ}

open BoundaryFamily RealizedFamily
variable {W : Slots d l → Ring h} {Q B : FamilyMatrix h r} {N : Mat r}
    {V : Variation (AffineLine.model P) r} {S : Set (Path x x)} {t : Vec n}

variable [Fintype S] (H : HodgeChart C W Q B v e V x N S)

open ConstantRank GaugeFamily
variable {k : ℕ} (D : Specialization.Chart (source C 0) k)

include H in
theorem HodgeChart.free_velocity (b : Vec k) (E : Mat r) :
    ∃ a : Vec n, fderiv ℂ (source C) 0 a = fderiv ℂ D.g 0 b ∧
      framePart (fderiv ℂ (active C (basis W)) 0 a) = E := by
  let F := fun t : ℂ => D.g (t • b)
  let L := fun t : ℂ => FrameTuple.matrix h r p + t • E
  let P' := fun t : ℂ => pack (F t) (L t)
  have hc : source C 0 = base h r p := congrArg (base h r) C.center
  have he : P' 0 = p := by simp only [P',F,L,zero_smul,add_zero,D.center,hc,pack_base_matrix]
  have ha : AnalyticAt ℂ (fun t : ℂ => t • b) 0 := analyticAt_id.smul analyticAt_const
  have hF : AnalyticAt ℂ F 0 := D.analytic.comp_of_eq ha (zero_smul _ _)
  have hP : AnalyticAt ℂ P' 0 := analytic_pack hF
    (fun i j => analyticAt_const.add (analyticAt_id.mul analyticAt_const))
  let J := retract C ∘ P'
  have h₀ : J 0 = 0 := by rw [show J 0 = retract C (P' 0) from rfl,he];exact sub_self _
  have hJ : AnalyticAt ℂ J 0 := (ProjectionPatches.analytic_retract C _).comp hP
  have ht := hP.continuousAt.tendsto
  rw [he] at ht
  have hb := ha.continuousAt.tendsto
  rw [zero_smul] at hb
  have hh : ∀ᶠ t in 𝓝 0, C.g (J t) = P' t := by
    filter_upwards [ht.eventually C.recover,hb.eventually D.lands] with t ht hs
    apply ht (saturated_specializes_of_base H.marking _)
    rw [show base h r (P' t) = F t from base_pack _ _,← hc]
    exact hs
  have hf : source C ∘ J =ᶠ[𝓝 0] F :=
    hh.mono (fun t he => (congrArg (base h r) he).trans (base_pack _ _))
  have hl : (framePart ∘ active C (basis W)) ∘ J =ᶠ[𝓝 0] L :=
    hh.mono (fun t he => (congrArg (FrameTuple.matrix h r) he).trans (matrix_pack _ _))
  have hA : AnalyticAt ℂ (source C) 0 := (analytic_base h r _).comp C.analytic
  have hd := (hA.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _ hJ.differentiableAt.hasDerivAt h₀.symm)
  have hg := ((active_analytic C W).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _
    hJ.differentiableAt.hasDerivAt h₀.symm)
  have hG := (frameLinear d l).hasFDerivAt.comp_hasDerivAt _ hg
  have ht : HasDerivAt (fun t : ℂ => t • b) b 0 := by simpa using (hasDerivAt_id' (0:ℂ)).smul_const b
  have hu := D.analytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _ ht (zero_smul ℂ b).symm
  have hL : HasDerivAt L E 0 := by simpa only [one_smul] using ((hasDerivAt_id' (0:ℂ)).smul_const E).const_add (FrameTuple.matrix h r p)
  exact ⟨_,hd.unique (hu.congr_of_eventuallyEq hf),hG.unique (hL.congr_of_eventuallyEq hl)⟩

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
