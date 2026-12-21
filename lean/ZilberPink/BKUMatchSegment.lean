import ZilberPink.BKUMatchDense
import ZilberPink.BKUMatchMatrix

/-!
# Horizontal changes of frame with one prescribed zero entry
-/

namespace ZilberPink.CurveMatch

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates Fuchsian
open scoped Matrix.Norms.Frobenius
variable {r n : ℕ} {P Q : Finset ℂ} {A : ℂ → Mat r} {B : ℂ → Mat n}

abbrev Index (r n : ℕ) := Fin 2 ⊕ (Fin n × Fin r)

def state (x y : ℂ) (T : Retract.Rect n r) : Index r n → ℂ := Sum.elim ![x,y] (fun a => T a.1 a.2)

def matrix (u : Index r n → ℂ) : Retract.Rect n r := fun i j => u (.inr (i,j))

theorem state_matrix (u : Index r n → ℂ) : state (u (.inl 0)) (u (.inl 1)) (matrix u) = u := by
  funext t
  rcases t with a | ⟨i,j⟩
  · fin_cases a <;> rfl
  rfl

/-- Time is displacement in the second line. One forbidden
entry determines the velocity along the first line. -/
structure Segment (P Q : Finset ℂ) (A : ℂ → Mat r) (B : ℂ → Mat n) (i : Fin n) (j : Fin r) where
  y : ℂ
  x : ℂ → ℂ
  T : ℂ → Retract.Rect n r
  ax : AnalyticAt ℂ x 0
  aT : AnalyticAt ℂ T 0
  hx : x 0 ∉ P
  hy : y ∉ Q
  pivot : (T 0 * A (x 0)) i j ≠ 0
  zero : ∀ᶠ t in 𝓝 0, T t i j = 0
  ode : ∀ᶠ t in 𝓝 0, HasDerivAt T (B (y+t) * T t - deriv x t • (T t * A (x t))) t

variable {i : Fin n} {j : Fin r} (H : Segment P Q A B i j)

def Segment.run (t : ℂ) := state (H.x t) (H.y+t) (H.T t)

theorem Segment.speed (ha : AnalyticAt ℂ A (H.x 0)) :
    ∀ᶠ t in 𝓝 0, deriv H.x t = (B (H.y+t) * H.T t) i j / (H.T t * A (H.x t)) i j := by
  have hc : ContinuousAt (fun t => (H.T t * A (H.x t)) i j) 0 :=
    (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.continuous.continuousAt.comp
      (analytic_mul H.aT (ha.comp H.ax)).continuousAt
  have hz : (fun t => H.T t i j) =ᶠ[𝓝 0] (fun _ => 0) := H.zero
  filter_upwards [H.ode,hc.eventually_ne H.pivot,hz.deriv] with t ht hn he
  rw [(Retract.derivative_entry ht i j).deriv,deriv_const] at he
  change (B (H.y+t) * H.T t) i j - deriv H.x t * (H.T t * A (H.x t)) i j = 0 at he
  exact (eq_div_iff hn).mpr (sub_eq_zero.mp he).symm

end
end ZilberPink.CurveMatch
