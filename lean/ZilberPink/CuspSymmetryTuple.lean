import ZilberPink.CuspSymmetryWitness
import ZilberPink.CuspSymmetryTest
import ZilberPink.CuspTupleCandidate

/-!
# Using the same branch to test a tuple of level elements
-/

namespace ZilberPink.Coordinates.CuspSymmetry

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix Tensor Twist PeriodSymmetry JointCusp ComplexGerms
open scoped Matrix.Norms.Elementwise
variable {k d r c : ℕ} {w : ℤ} {a : Fin r → ℤ}
    {Q : Matrix (Fin r) (Fin r) ℚ} {B D : Mat r} {e : RationalChange r}

variable {Γ : Subgroup (RationalChange r)} {K : ℕ} {N : Fin k → Mat r}
    {test : (Vec k × Vec d) → (Fin c → Mat r) → Prop} {H : Vec k × Vec d → Mat r}

theorem Detects.tuple_iff (h : Detects w a Q D K) (hQ : Γ ≤ isometries Q) (hI : ∀ e ∈ Γ, e.integral)
    {x : Vec k × Vec d} {z : Vec k} (hB : Polarized w a Q (H (z,x.2))) :
    tupleTest (fun E : Family Γ c => code w D E.val) (fun E y t => test y (untwist N E.val t))
        (tag 2 1 w a) (rep 2 1 w ∘ H) x z ↔ Good a H N Γ test x z := by
  constructor
  · rintro ⟨E,he,ht⟩
    exact ⟨E.1,E.2.1,fun i => ⟨E.2.2 i,(h.family_iff hQ hI E hB).mp he i⟩,ht⟩
  rintro ⟨E,hi,he,ht⟩
  let U : Family Γ c := ⟨E,hi,fun i => (he i).1⟩
  exact ⟨U,(h.family_iff hQ hI U hB).mpr (fun i => (he i).2),ht⟩

theorem all_branches : ∀ᶠ x in 𝓝 (0:Vec k × Vec d), divisor x ≠ 0 →
    ∀ z, down z = x.1 → (z,x.2) ∈ region k d := by
  filter_upwards [ordinary_near] with x hx he z hz
  refine ⟨fun i => WeightEstimate.upper_of_exp ?_,Metric.ball_subset_ball (by norm_num) (hx he).2.1⟩
  change ‖down z i‖ < 1
  rw [hz]
  exact ((hx he).1 i).2

end
end ZilberPink.Coordinates.CuspSymmetry
