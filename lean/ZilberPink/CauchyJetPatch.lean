import ZilberPink.CauchyJetCancellation
import ZilberPink.FrameTaylorShift
import Mathlib.Analysis.CStarAlgebra.Matrix

namespace ZilberPink.CauchyJet

open Set Function Filter
open scoped Topology
noncomputable section


open Metric

open FrameTaylor
open scoped Matrix.Norms.L2Operator
variable {I : Type} [Fintype I] [DecidableEq I]

/-- A is the inverse frame centered at p, B the frame centered at q. -/
structure Patch (p q : ℂ) (A B : ℂ → Matrix I I ℂ) (r M : ℝ) : Prop where
  pos : 0 < r
  close : ‖p-q‖ ≤ r/4
  analyticA : ∀ z, ‖z‖ ≤ r/2 → ∀ i j, AnalyticAt ℂ (fun t => A t i j) z
  analyticB : ∀ z, ‖z‖ ≤ r → ∀ i j, AnalyticAt ℂ (fun t => B t i j) z
  boundA : ∀ z, ‖z‖ ≤ r/2 → ‖A z‖ ≤ M
  boundB : ∀ z, ‖z‖ ≤ r → ‖B z‖ ≤ M
  inverse : ∀ᶠ t in 𝓝 0, B ((p-q)+t) * A t = 1

def jets (A : ℂ → Matrix I I ℂ) (k : ℕ) : Matrix I I ℂ :=
  fun i j => OrbitDescent.Jet.coeff (fun t => A t i j) k

namespace Patch
variable {d : ℕ} {p q : ℂ} {A B : ℂ → Matrix I I ℂ} {r M : ℝ} (H : Patch p q A B r M)
    (v : Modes I d → ℂ)

def first (_H : Patch p q A B r M) (v : Modes I d → ℂ) :=
  read d (fun t => (A t).mulVec (polynomial v t))

def second (t : ℂ) := (B t).mulVec (polynomial (H.first v) ((q-p)+t))

def error (l : ℕ) (t : ℂ) := H.second v ((p-q)+t) - polynomial (read l (H.second v)) ((p-q)+t)

include H

theorem nonneg : 0 ≤ M := (norm_nonneg (B 0)).trans (H.boundB 0 (by simpa using H.pos.le))

theorem a_zero (i j : I) : AnalyticAt ℂ (fun t => A t i j) 0 :=
  H.analyticA 0 (by simp;linarith [H.pos]) i j

theorem b_zero (i j : I) : AnalyticAt ℂ (fun t => B t i j) 0 :=
  H.analyticB 0 (by simpa using H.pos.le) i j

theorem second_analytic (z : ℂ) (hz : ‖z‖ ≤ r) (i : I) :
    AnalyticAt ℂ (fun t => H.second v t i) z :=
  analytic_mulVec (H.analyticB z hz) (poly_analytic _ _ _) i

theorem first_read : read d (fun t => H.second v ((p-q)+t)) = v := by
  have hC (i j : I) : AnalyticAt ℂ (fun t => B ((p-q)+t) i j) 0 :=
    (H.analyticB _ (H.close.trans (by linarith [H.pos])) i j).comp_of_eq
      (analyticAt_const.add analyticAt_id) (add_zero _)
  have hp := polynomial_at v 0
  have he := multiply_read hC (polynomial_at (H.first v) 0) (analytic_mulVec H.a_zero hp)
    (read_polynomial (H.first v))
  have hs (t : ℂ) : H.second v ((p-q)+t) = (B ((p-q)+t)).mulVec (polynomial (H.first v) t) := by
    unfold second
    rw [show (q-p) + (p-q+t) = t by ring]
  rw [funext hs,he]
  refine (read_congr ?_).trans (read_polynomial v)
  filter_upwards [H.inverse] with t ht
  rw [Matrix.mulVec_mulVec,ht,Matrix.one_mulVec]

/-- Error comes entirely from the second Taylor truncation. -/
theorem error_read (l : ℕ) : read d (H.error v l) = v - (transport p q (jets A) (jets B) d l).mulVec v := by
  have ha (i) : AnalyticAt ℂ (fun t => H.second v ((p-q)+t) i) 0 :=
    (H.second_analytic v _ (H.close.trans (by linarith [H.pos])) i).comp_of_eq
      (analyticAt_const.add analyticAt_id) (add_zero _)
  unfold error
  rw [read_sub ha (poly_analytic _ _ _),H.first_read v]
  exact congrArg (v-·) (transport_read p q A B H.a_zero H.b_zero v l).symm

end Patch
end
end ZilberPink.CauchyJet
