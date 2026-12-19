import ZilberPink.DyadicIndexArc
import ZilberPink.DyadicIndexDerivative
import ZilberPink.DyadicIndexVelocity

/-!
# Stable submodules under the coefficient action

A fixed positive multiple of the infinitesimal action of
every integral Lie direction preserves every stable submodule.
-/

namespace ZilberPink.Coordinates.PadicLie

open Set Filter DyadicOrbit DyadicOrbit.MatrixRows DyadicOrbit.ShortRows
open scoped Topology
noncomputable section
local notation "R" => ℤ_[2]
local notation "K" => ℚ_[2]

variable {r d : ℕ} {G : Set (Mat r)}

theorem action_operator {Γ : Type} [Group Γ] (τ : Γ →* Square r R) (g : Γ) (x : Space (Poly.width r d)) :
    (coefficientAction τ d).ρ g x = (Poly.operator d (τ g)).mulVec x :=
  funext fun i => coefficient_apply τ g i x

private theorem inField_mulVec {q : ℕ} (B : Square q R) (x : Space q) :
    Action.inField (B.mulVec x) = (B.map (algebraMap R K)).mulVec (Action.inField x) := by
  funext i
  simp only [Action.inField,Matrix.mulVec,dotProduct,map_sum,map_mul,Matrix.map_apply]

theorem velocity_on_stable (hG : RationalGroup G)
    {D : Submodule R (Space (Poly.width r d))}
    (hD : (coefficientAction (representation (group hG 2)) d).Stable D)
    {X : Square r ℤ} (hx : X.map (Int.castRingHom ℂ) ∈ lieSpace hG) :
    ∀ v ∈ D, (Action.derivativeScale (Poly.width r d) : R) •
      ((Poly.velocity d ℤ X).map (Int.castRingHom R)).mulVec v ∈ D := by
  intro v hv
  let A := coefficientAction (representation (group hG 2)) d
  obtain ⟨g,hg⟩ := arc_mem hG hx four_mem_disk
  let F := fun t : K => (Poly.operator d (arc X t)).mulVec (Action.inField v)
  let z := ((Poly.velocity d ℤ X).map (Int.castRingHom R)).mulVec v
  apply A.scaled_derivative hD g hv (F := F) (z := z)
  · intro n
    rw [show A.ρ (g^n) v = _ from action_operator _ _ _,inField_mulVec,Poly.operator_map]
    change F ((n:K)*4) = (Poly.operator d (inField (g^n).val)).mulVec (Action.inField v)
    rw [show (g^n).val = g.val^n from rfl,map_pow,hg,← arc_nat _ four_mem_disk]
  have hm : ((Poly.velocity d ℤ X).map (Int.castRingHom R)).map (algebraMap R K) =
      Poly.velocity d K (X.map (Int.castRingHom K)) := by
    rw [Poly.velocity_cast]
    ext i j
    exact map_intCast (algebraMap R K) _
  have hz : Action.inField z = (Poly.velocity d K (X.map (Int.castRingHom K))).mulVec (Action.inField v) := by
    unfold z
    rw [inField_mulVec,hm]
  rw [hz]
  intro i
  have hd := Poly.deriv_operator d (X := X.map (Int.castRingHom K)) (arc_zero X) (deriv_arc X)
  change HasDerivAt (fun t => ∑ j, Poly.operator d (arc X t) i j * Action.inField v j)
    (∑ j, Poly.velocity d K (X.map (Int.castRingHom K)) i j * Action.inField v j) 0
  exact HasDerivAt.fun_sum fun j _ => (hd i j).mul_const (Action.inField v j)

end
end ZilberPink.Coordinates.PadicLie
