import ZilberPink.EllipticFactorDescent
import ZilberPink.SPJointPowers
import ZilberPink.SPPowerArithmetic

/-!
# External powers of an elliptic system
-/

namespace ZilberPink.Legendre.Factors

open Set Coordinates
noncomputable section

variable {I : Type} {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m d : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m} {W : WeightedVariation M 1}
    {u : X → I → ℂ}

def Parameters.pullbacks (P : Parameters W u) (f : Fin d → T → X)
    (h : ∀ i, N.RegularInCharts M (f i)) :
    Parameters (joint (fun i => WeightedVariation.pullback (h i) W))
      (fun x (j : Fin d × I) => u (f j.1 x) j.2) where
  avoids x j := P.avoids (f j.1 x) j.2
  factors x := tuple x (fun i => WeightedVariation.pullback (h i) W)
    (fun i => periods (u (f i x))) (fun i => P.factors (f i x))

section

variable (D B : ModelObj) {V : WeightedVariation B.M 1} {v : B.X → I → ℂ}

def external (v : B.X → I → ℂ) (k : ℕ) (x : (D.power B k).X) (p : Fin k × I) : ℂ :=
  v (D.slot B k p.1 x) p.2

def Parameters.power (P : Parameters V v) (k : ℕ) :
    Parameters (D.joint B V k) (external D B v k) := by
  have he : D.joint B V k = joint (fun i => WeightedVariation.pullback (D.slot_regular B k i) V) := by
    unfold ModelObj.joint ModelObj.slotList joint
    rw [List.ofFn_eq_map]
  rw [he]
  exact P.pullbacks (D.slot B k) (D.slot_regular B k)

variable (hD : D.M.StableOverAlgebraics) (hB : B.M.StableOverAlgebraics)
    (he : ∀ (σ : ArithmeticAut) x, v (hB.act σ x) = σ ∘ v x)
include he

theorem external_act (k : ℕ) (σ : ArithmeticAut) (x : (D.power B k).X) :
    external D B v k ((D.power_stable B hD hB k).act σ x) = σ ∘ external D B v k x := by
  funext p
  simp only [external,Function.comp_apply,D.slot_act B hD hB,he]

variable [Finite I] (P : Parameters V v) (k : ℕ) {Y : Subvariety (D.power B k).X}
include hD P

theorem Parameters.power_special_defined (hY : Y ∈ (D.joint B V k).V.data.special) :
    Chow.DefinedOverAlgebraics (D.power B k).M.chow (Y : Set (D.power B k).X) :=
  (P.power D B k).special_defined (D.power_stable B hD hB k) (external_act D B hD hB he k)
    (D.power B k).smooth hY

theorem Parameters.power_optimum_defined {A : Set (D.power B k).X}
    (hA : Chow.DefinedOverAlgebraics (D.power B k).M.chow A)
    (hY : Y ∈ optima (D.joint B V k).V.data.e (inside A)) :
    Chow.DefinedOverAlgebraics (D.power B k).M.chow (Y : Set (D.power B k).X) :=
  (P.power D B k).optimum_defined (D.power_stable B hD hB k) (external_act D B hD hB he k)
    (D.power B k).smooth hA hY

end
end
end ZilberPink.Legendre.Factors
