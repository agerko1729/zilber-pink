import ZilberPink.PolynomialEvaluations
import ZilberPink.PointDropHeight
import ZilberPink.AffinePointPolynomial

/-!
# The least degree needed to contain the bounded-height point drops
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace AffinePrincipal

open PrimeChart MvPolynomial
variable {d : ℕ} (p : Pol d)

variable (hp : p ≠ 0) {r : ℕ} (V : Variation (obj p hp).M r)

def EquationBelow (H D : ℕ) : Prop :=
  ∃ q : Pol d, q ≠ 0 ∧ q.totalDegree ≤ D ∧
    ∀ x ∈ V.pointsBelow H, MvPolynomial.eval (back p x).val q = 0

theorem exists_equationBelow (H : ℕ) : ∃ D, EquationBelow p hp V H D := by
  obtain ⟨q,hq,h⟩ := exists_separator p hp isClosed_closure (V.closure_pointsBelow_ne_univ H)
  exact ⟨q.totalDegree,q,hq,le_rfl,fun x hx => h x (subset_closure hx)⟩

/-- Well-defined at every cutoff, including when there are no drops. -/
def leastDegree (H : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_equationBelow p hp V H)

theorem leastDegree_le (H D : ℕ) : leastDegree p hp V H ≤ D ↔ EquationBelow p hp V H D := by
  classical
  refine ⟨fun h => ?_,Nat.find_min' (exists_equationBelow p hp V H)⟩
  obtain ⟨q,hq,hd,he⟩ := Nat.find_spec (exists_equationBelow p hp V H)
  exact ⟨q,hq,hd.trans h,he⟩

theorem leastDegree_mono : Monotone (leastDegree p hp V) := by
  intro H K h
  apply (leastDegree_le p hp V H _).mpr
  obtain ⟨q,hq,hd,he⟩ := (leastDegree_le p hp V K _).mp le_rfl
  exact ⟨q,hq,hd,fun x hx => he x (V.pointsBelow_mono h hx)⟩

/-- Uniformity in the cutoff is exactly what produces a single
polynomial. Its coefficients need not be controlled. -/
theorem uniform_degree_iff (D : ℕ) :
    (∀ H, leastDegree p hp V H ≤ D) ↔
      ∃ q : Pol d, q ≠ 0 ∧ q.totalDegree ≤ D ∧ ∀ x : (obj p hp).X,
        V.pointOrbitRank x + d < V.data.a (whole (obj p hp).X) →
          MvPolynomial.eval (back p x).val q = 0 := by
  have he (x : (obj p hp).X) : V.pointOrbitRank x < V.data.e (whole (obj p hp).X) ↔
      V.pointOrbitRank x + d < V.data.a (whole (obj p hp).X) := by
    rw [Variation.source_defect_sdim,dimension p hp]
    omega
  constructor
  · intro h
    let S := {x | V.pointOrbitRank x < V.data.e (whole (obj p hp).X)}
    obtain ⟨T,hT,hv⟩ := finite_degree_witnesses (fun x : (obj p hp).X => (back p x).val) D S
    let c := fun x : (obj p hp).X => V.intrinsicHeight (point x)
    obtain ⟨q,hq,hd,hz⟩ := (leastDegree_le p hp V (T.sup c) D).mp (h _)
    exact ⟨q,hq,hd,fun x hx => hv q hd (fun y hy => hz y ⟨hT hy,Finset.le_sup (f := c) hy⟩)
      x ((he x).mpr hx)⟩
  rintro ⟨q,hq,hd,hz⟩ H
  exact (leastDegree_le p hp V H D).mpr ⟨q,hq,hd,fun x hx => hz x ((he x).mp hx.1)⟩


end AffinePrincipal
end
end ZilberPink.Coordinates
