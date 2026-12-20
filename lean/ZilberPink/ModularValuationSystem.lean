import ZilberPink.ModularValuationGraph
import ZilberPink.EALow

/-! The modular denominator test for elliptic systems on any smooth base. -/

namespace ZilberPink.Legendre.ModularValuation

open CM Set Function Filter
open scoped Topology
noncomputable section

open Coordinates Factors
variable {k : ℕ} {a c : Vec k} (H : Pattern a c) (hk : 3 ≤ k)
include H hk

theorem Pattern.classes_bound {τ : Fin k → ℂ} (hτ : ∀ i, 0 < (τ i).im)
    (hr : RelatedValues a c (fun i => Delta.J (τ i) + 768)) :
    k ≤ (classes τ).ncard + 1 := by
  choose u hu hu' he using fun i => exists_jInvariant (Delta.J (τ i) + 768)
  have hp (i) : u i ∉ twice := by simp [twice,hu i,hu' i]
  have hs (i) : 0 < (periods u i).im := (Patch.pick _).positive_value (PlaneGraph.mem_pick (hp i))
  have hj (i) : Delta.J (τ i) = Delta.J (periods u i) :=
    add_right_cancel ((he i).symm.trans (Delta.J_patch _ (PlaneGraph.mem_pick (hp i))).symm)
  rw [classes_eq_of_J_eq hτ hs hj,classes_periods u hp]
  have hf : RelatedValues a c (jInvariant ∘ u) := by rw [show jInvariant ∘ u = _ from funext he];exact hr
  simpa only [Nat.card_fin] using H.rank_bound (by simpa using hk) (hf.curve hp)

variable {S : ModelObj} {r : ℕ} (V : Variation S.M r) (U : Fin k → UpperCharts S.M)
    (hr : ∀ x, V.pointOrbitRank x = (classes (fun i => (U i).value x x)).ncard)
include hr

theorem Pattern.modular_spread {A : Set S.X} (he : ∀ x ∈ A, RelatedValues a c (fun i => (U i).jValue x)) :
    V.OrbitSpreadLE A 1 := by
  intro x _ y hy
  rw [hr,hr]
  have hu : (classes (fun i => (U i).value x x)).ncard ≤ Nat.card (Fin k) :=
    (ncard_image_le (toFinite _)).trans (ncard_le_card _)
  have hl := H.classes_bound hk (fun i => (U i).pos y y ((U i).covers y)) (he y hy)
  rw [Nat.card_fin] at hu
  omega

theorem Pattern.zilberPink (he : ∀ x, RelatedValues a c (fun i => (U i).jValue x)) :
    Variation.PullbackZilberPink (A:=S) V :=
  V.pullbackZilberPink_iff.mpr
    (V.finiteOptima_of_orbitSpread (H.modular_spread hk V U hr fun x _ => he x))

end
end ZilberPink.Legendre.ModularValuation
