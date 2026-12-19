import ZilberPink.YDAdjacent
import ZilberPink.YHQuadratic

/-!
# Logarithmic averages in a flat marking
-/

namespace ZilberPink.Energy.Hermitian

open MeasureTheory Matrix
open scoped ComplexOrder Matrix.Norms.Elementwise

variable {r : ℕ}

structure Chart (r : ℕ) where
  disk : Disk
  H : ℂ → Mat r
  pos : ∀ x ∈ disk.region, (H x).PosDef
  smooth : ∀ x ∈ disk.region, ContDiffAt ℝ 1 H x

namespace Chart

variable (P Q : Chart r)

noncomputable def mean (v : Vec r) := ∫ z, logNorm (P.H z) v ∂P.disk.prob

theorem integrable {v : Vec r} (hv : v ≠ 0) :
    Integrable (fun z => logNorm (P.H z) v) P.disk.prob := by
  refine P.disk.integrable fun x hx => ?_
  exact ((((qForm v).continuous.continuousAt.comp (P.smooth x hx).continuousAt).log
    (qForm_pos (P.pos x hx) hv).ne').div_const _).continuousWithinAt

theorem homogeneous : LogHomogeneous P.mean := by
  intro a ha v hv
  unfold mean
  have ht : (fun z => logNorm (P.H z) (a • v)) =ᵐ[P.disk.prob]
      (fun z => Real.log ‖a‖ + logNorm (P.H z) v) :=
    P.disk.carried.mono fun z hz => logNorm_homogeneous (P.pos z hz) a ha v hv
  rw [integral_congr_ae ht, integral_add (integrable_const _) (P.integrable hv)]
  simp

def Closes (A : Mat r) : Prop :=
  Q.disk = P.disk ∧ ∀ z ∈ P.disk.region, Q.H z = Aᴴ * P.H z * A

theorem Closes.mean_eq {P Q : Chart r} {A : Mat r} (h : Closes P Q A) (v : Vec r) :
    Q.mean v = P.mean (A.mulVec v) := by
  rw [mean, mean, h.1]
  refine integral_congr_ae (P.disk.carried.mono fun z hz => ?_)
  change logNorm (Q.H z) v = logNorm (P.H z) (A.mulVec v)
  rw [logNorm, logNorm, h.2 z hz, qForm_change]

end Chart
end ZilberPink.Energy.Hermitian
