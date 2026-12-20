import ZilberPink.SpinJetThree
import ZilberPink.GaugeCorrectionFlow

/-!
# Vanishing of coefficient velocity over the algebraic numbers
-/

namespace ZilberPink.Fuchsian.SpinSquare.PointField

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
open scoped Matrix.Norms.Frobenius
open Matrix AffineLine PlaneVariation
variable {r : ℕ} {P : Finset ℂ} {V : Variation (model P) r} {A : ℂ → Mat r}

open Infinitesimal
variable (δ : ArithmeticDerivation)

theorem arithmetic_velocity (ha : ArithmeticRegular P A) (h : Regular P A)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) {x : ℂ} (hx : x ∉ P) : arithVel δ A x = 0 := by
  by_contra hn
  have hh := ((arithVel_analytic (δ:=δ) h hx).continuousAt.eventually_ne hn).and
    (P.finite_toSet.isClosed.isOpen_compl.eventually_mem hx)
  have hu : Tendsto (fun z : Fin 1 → ℂ => z 0) (𝓝 (fun _ => x)) (𝓝 x) := (continuous_apply _).tendsto _
  have ht := hu.eventually hh
  obtain ⟨t,⟨hn',ht'⟩,hq,_⟩ := mem_closure_iff_nhds.mp (Specialization.algebraic_dense (fun _ : Fin 1 => x)) _ ht
  apply hn'
  change δ.mat (A (t 0)) - δ (t 0) • deriv A (t 0) = 0
  rw [δ.kills_equivariant (ha.equivariant hp) ht' (hq 0),δ.kills (hq 0),zero_smul,sub_zero]

end
end ZilberPink.Fuchsian.SpinSquare.PointField
