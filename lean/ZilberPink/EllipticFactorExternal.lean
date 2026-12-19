import ZilberPink.EllipticFactorClassification
import ZilberPink.EllipticFactorPower

/-!
# Independent elliptic coordinates on external powers
-/

namespace ZilberPink.Legendre.Factors

open Set Coordinates AffineLine
noncomputable section

variable {I : Type} (D B : ModelObj) (f : I → B.X → Space twice) (k : ℕ)

def externalMap (i : Fin k × I) : (D.power B k).X → Space twice :=
  f i.2 ∘ D.slot B k i.1

theorem values_externalMap : values (externalMap D B f k) = external D B (values f) k := rfl

variable {f} (hf : ∀ i, B.M.RegularInCharts line.M (f i)) (hi : Function.Injective (values f))

theorem external_regular (hf : ∀ i, B.M.RegularInCharts line.M (f i)) (i : Fin k × I) :
    (D.power B k).M.RegularInCharts line.M (externalMap D B f k i) :=
  (hf i.2).comp (D.slot_regular B k i.1)

theorem external_injective (hi : Function.Injective (values f)) :
    Function.Injective (fun x => (D.param B k x,values (externalMap D B f k) x)) := by
  intro x y h
  obtain ⟨hp,hv⟩ := Prod.mk.inj h
  exact D.power_ext B hp (fun i => hi (funext (fun j => congrFun hv (i,j))))

variable (hd : sdim (whole B.X) = Nat.card I)

theorem external_dim (hd : sdim (whole B.X) = Nat.card I) :
    sdim (whole (D.power B k).X) = sdim (whole D.X) + Nat.card (Fin k × I) := by
  rw [D.dim_power,hd,Nat.card_prod,Nat.card_fin,Nat.cast_mul]

variable [Finite I] {W : WeightedVariation B.M 1} (P : Parameters W (values f))
include P hf hi hd

theorem Parameters.power_domain :
    (D.joint B W k).V.data.a (whole (D.power B k).X) = Nat.card (Fin k × I) :=
  (P.power D B k).full_domain (D.param_regular B k) (external_regular D B k hf)
    (external_injective D B k hi) (external_dim D B k hd)

theorem Parameters.power_special_iff_dimension (Y : Subvariety (D.power B k).X) :
    Y ∈ (D.joint B W k).V.data.special ↔
      sdim Y = sdim (whole D.X) + (D.joint B W k).V.data.a Y :=
  (P.power D B k).special_iff_dimension (D.param_regular B k) (external_regular D B k hf)
    (external_injective D B k hi) (external_dim D B k hd) Y

theorem Parameters.power_special_iff_pattern (Y : Subvariety (D.power B k).X) :
    Y ∈ (D.joint B W k).V.data.special ↔ ∃ u, Pattern (externalMap D B f k) Y u ∧
      sdim Y = sdim (whole D.X) + (parameterClasses u).ncard :=
  (P.power D B k).special_iff_pattern (D.param_regular B k) (external_regular D B k hf)
    (external_injective D B k hi) (external_dim D B k hd) Y

end
end ZilberPink.Legendre.Factors
