import ZilberPink.ReadingPlane
import ZilberPink.ReadingRelabel

/-!
# Tangent distances for nested and independent balanced readings
-/

namespace ZilberPink.Entropy

open Function Set Filter
open scoped Topology
noncomputable section


namespace ReadingPlanes
variable {Ω X E B C : Type} [Fintype Ω] [MetricSpace X] [Fintype E] [Fintype B] [Fintype C]
  [Nonempty B] [Nonempty C] (R : ReadingPlanes Ω X)

theorem nested (f : E ≃ B × C) {u : Ω → E} (h : Balanced u) :
    dist (R.ray u) (R.ray (Prod.fst ∘ f ∘ u))^2 =
      Real.log (Fintype.card E) - Real.log (Fintype.card B) := by
  have he : Real.log (Fintype.card E) = Real.log (Fintype.card B) + Real.log (Fintype.card C) := by
    rw [Fintype.card_congr f,Fintype.card_prod,Nat.cast_mul,Real.log_mul]
    all_goals exact (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hv := (R.joint (u := Prod.fst ∘ f ∘ u) (v := Prod.snd ∘ f ∘ u) (h.relabel f)).2
  change dist (R.ray (f ∘ u)) (R.ray (Prod.fst ∘ f ∘ u))^2 = _ at hv
  have hh : R.ray (f ∘ u) = R.ray u := by unfold ray; rw [R.relabel]
  rw [hh] at hv
  linarith only [hv,he]

theorem independent {u : Ω → B} {v : Ω → C} (hu : Balanced u) (hv : UniformSplit u v) :
    dist (R.ray u) (R.ray v)^2 = Real.log (Fintype.card B) + Real.log (Fintype.card C) :=
  (R.joint (hv.balanced_joint hu)).1

end ReadingPlanes

end
end ZilberPink.Entropy
