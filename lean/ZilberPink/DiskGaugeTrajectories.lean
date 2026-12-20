import ZilberPink.DiskGaugeDependence
import ZilberPink.GaugeLineProject

/-!
# All comparison germs with fixed coefficient bounds
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FilteredLine

open DiskFlow DifferentialTests

structure Trajectory (P : Finset ℂ) (r n : ℕ) (e : Option (Fin r) → ℕ) (x : ℂ) where
  system : Bool → Data r
  c : Bool → Coeffs r n → ℂ
  gauge : Bool → ℂ → Mat r
  eval : ∀ b i z, z ∉ P → system b i z = family P e (c b) i z
  equation : ∀ b, ∀ᶠ z in 𝓝 x, Between (system b none) (system (!b) none) (gauge b) z

namespace Trajectory
variable {P : Finset ℂ} {r n : ℕ} {e : Option (Fin r) → ℕ} {x : ℂ}
local notation "Ω" => Trajectory P r n e x

abbrev Key (r n : ℕ) := Bool × (Coeffs r n ⊕ (Fin r × Fin r))

def state : Key r n → Ω → ℂ → ℂ
  | (b, .inl i), y, _ => y.c b i
  | (b, .inr (i,j)), y, t => y.gauge b t i j

theorem mat (b : Bool) : MatGen state x (fun y : Ω => y.gauge b) :=
  fun i j => Generated.coord (b,Sum.inr (i,j))

theorem data (hx : x ∉ P) (b : Bool) : DataGen state x (fun y : Ω => y.system b) :=
  gen_family hx (fun i => Generated.coord (b,Sum.inl i)) (fun y => y.eval b)

theorem stable (hx : x ∉ P) : Stable (state (P := P) (n := n) (e := e) (x := x)) x := by
  constructor
  · rintro ⟨b,i|⟨j,k⟩⟩ y
    · exact analyticAt_const
    exact analytic_entry (between_analytic (y.equation b)) _ _
  rintro ⟨b,i|⟨j,k⟩⟩
  · refine (Generated.const 0).congr fun y => Eventually.of_forall fun t => ?_
    exact (deriv_const _ _).symm
  exact gen_derivative (data hx b) (data hx (!b)) (mat b) (fun y => y.equation b) j k

end Trajectory

end FilteredLine
end
end ZilberPink.Fuchsian
