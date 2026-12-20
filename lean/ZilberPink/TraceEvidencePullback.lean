import ZilberPink.TraceEvidenceCurvature
import ZilberPink.TraceEvidenceRetract

/-!
# Pointwise formula for the correction of a horizontal summand

This formula requires no choice of velocity of a lift at a
vertex. It is compatible with permutation of the sheets there.
-/

namespace ZilberPink.Fuchsian.Infinitesimal.TraceEvidence

open Filter Function Set Metric PathCover Coordinates DiskFlow Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {r : ℕ} {P : Finset ℂ} {A B F U : ℂ → Mat r}

open Retract
variable {d s : ℕ} {D : Form d s}

structure Data (d r s : ℕ) where
  z : Vec d
  K : Rect s r
  W : Rect r s

namespace Data

variable {v : ℂ → Data d r s} {t : ℂ}

def value (D : Form d s) (δ : ArithmeticDerivation) (A : ℂ → Mat r) (t : ℂ) (w : Data d r s) :=
  w.W * (D.C w.z (δ ∘ w.z) * w.K - w.K.map δ) - δ t • A t

structure Restricts (D : Form d s) (A : ℂ → Mat r) (v : ℂ → Data d r s) (t : ℂ) : Prop where
  lands : (v t).z ∈ D.locus
  sectionMap : HasDerivAt (K ∘ v) (D.equation (z ∘ v) t * (v t).K - (v t).K * A t) t
  retraction : HasDerivAt (W ∘ v) (A t * (v t).W - (v t).W * D.equation (z ∘ v) t) t
  split : (v t).W * (v t).K = 1

theorem Restricts.formula (h : Restricts D A v t) (δ : ArithmeticDerivation) :
    projected δ (W ∘ v) (D.correction δ (z ∘ v)) (K ∘ v) t = value D δ A t (v t) := by
  unfold projected value Form.correction speed dot
  erw [h.sectionMap.deriv,map_sub,map_smul]
  simp only [Function.comp_apply,Form.equation,Matrix.sub_mul,Matrix.mul_sub,smul_sub,
    Matrix.mul_smul,Matrix.smul_mul,←Matrix.mul_assoc,h.split,Matrix.one_mul]
  abel

theorem solves (δ : ArithmeticDerivation) (hA : DifferentiableAt ℂ A t)
    (h : ∀ᶠ u in 𝓝 t, Restricts D A v u)
    (hg : ∀ i, AlgebraicGerm (fun u => (v u).z i) t)
    (hk : ∀ i j, AlgebraicGerm (fun u => (v u).K i j) t) :
    SolvesAt A (arithVel δ A) (fun u => value D δ A u (v u)) t := by
  have he := h.self_of_nhds
  have hf := D.solves δ (g:=z ∘ v) (h.mono fun _ hu => hu.lands) hg
  have hd := D.differential (g:=z ∘ v) he.lands (analyticAt_pi_iff.mpr fun i => (hg i).1)
  have hu := project_correction δ hA hd.differentiableAt (h.mono fun _ hh => hh.sectionMap) hk
    he.retraction he.split hf
  have hv : (fun u => value D δ A u (v u)) =ᶠ[𝓝 t]
      projected δ (W ∘ v) (D.correction δ (z ∘ v)) (K ∘ v) :=
    h.mono fun _ hh => (hh.formula δ).symm
  unfold SolvesAt
  rw [hv.self_of_nhds]
  exact hu.congr_of_eventuallyEq hv

end Data
end
end ZilberPink.Fuchsian.Infinitesimal.TraceEvidence
