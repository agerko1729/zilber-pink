import ZilberPink.ABGProduct
import ZilberPink.ABGPacket
import ZilberPink.ABGLevel

/-!
# A finite model of the short-band calculation

Here the objects in translated copies are defined by
transporting one finite group. This verifies the elementary
size laws and their compatibility. The construction does
not choose embeddings, realize the jet filtration, or
supply arithmetic estimates on the sizes.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]
variable {E Γ : Type} [AddCommGroup E] [Module R E] [Group Γ]

namespace Action.Translates

variable {A : Action Γ E} (S : A.Translates) {b c : ℕ} {j : Fin b → ℕ}
    (G : AddSubgroup (∀ i, A.Wire c (j i)))

include S in
theorem finite_band (m : ℕ) : Finite (A.Band m) :=
  Finite.of_injective _ (S.band_bijective m).1

def productModel : A.WireMeasurements c j := by
  letI (i : Fin b) : Finite (A.Band (j i)) := S.finite_band _
  exact productMeasurements G (fun i k => A.wireRow c (j k) (S.g i))

theorem packets_productModel {m : ℕ} (hm : ∀ k, j k ≤ m) : S.Packets (S.productModel G) m := by
  refine ⟨hm,fun _ _ => Set.mem_univ _,fun i => ⟨S.g i,rfl,fun k => ?_⟩⟩
  rw [S.wire_transport c (hm k) (rfl : S.mark m (S.g i) = S.mark m (S.g i))]
  exact le_rfl

theorem productModel_weight {m d w : ℕ} (hm : ∀ k, j k ≤ m) {C length : ℝ}
    (h : SizeBounds (S.productModel G) d w C length) :
    length * w + h.indexTerm ≤ 4 * C * d * finrank R E :=
  (S.packets_productModel G hm).weight_add_index h

end Action.Translates

end
end ZilberPink.DyadicOrbit
