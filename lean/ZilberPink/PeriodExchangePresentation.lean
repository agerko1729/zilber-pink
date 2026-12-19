import ZilberPink.PeriodExchangeLevel

/-!
# A lattice presentation retains exactly the period identifications at the chosen level
-/

namespace ZilberPink.Coordinates.PeriodSymmetry

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix
variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open Variation
variable {T X : Type} [TopologicalSpace T] [TopologicalSpace X] [IrreducibleSpace X]
    {n m : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m} {V : Variation M r}
    {z : X} {Γ : Subgroup (RationalChange r)} {hΓ : V.monodromyGroup z ≤ Γ}

variable {hs : M.Smooth} (P : V.IntegralPresentation hs z Γ) (g : V.monodromyGroup z ≤ Γ)

theorem marked_presentation : Marked (P.lattice.variation hs) (P.lattice.monodromyGroup_le hs g) := by
  let D := P.lattice
  let W := D.variation hs
  refine ⟨fun _ => rfl,P.isometry,P.integral,?_,?_⟩
  · intro i j x hi hj
    obtain ⟨t,ht,he⟩ := D.overlap hi hj
    rw [D.transition_eq hs,he]
    exact (D.e.conj_mem_conjugateGroup Γ t).mpr (g ht)
  intro x
  obtain ⟨γ,hγ⟩ := V.exists_referenceTransport z x
  rw [W.chosenPeriodMap_eq_class _ γ]
  apply congrArg
  apply Subtype.ext
  rw [D.transportedFrame hs]
  change D.e.l * ((V.transportChange γ).l * V.H x x) = (D.e * V.referenceTransport z x).l * V.H x x
  rw [hγ,RationalChange.mul_l,mul_assoc]

theorem same_presentation (x y : X) :
    V.chosenPeriodMap g x = V.chosenPeriodMap g y ↔
      (P.lattice.variation hs).chosenPeriodMap (P.lattice.monodromyGroup_le hs g) x =
      (P.lattice.variation hs).chosenPeriodMap (P.lattice.monodromyGroup_le hs g) y := by
  rw [← V.hodgePeriodMap_eq_iff hs g,← (P.lattice.variation hs).hodgePeriodMap_eq_iff hs,
    ← P.periodMap_eq,← P.periodMap_eq,P.identification.homeo.injective.eq_iff]
end
end ZilberPink.Coordinates.PeriodSymmetry
