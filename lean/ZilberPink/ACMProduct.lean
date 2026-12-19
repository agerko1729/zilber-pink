import ZilberPink.ACJSplit
import ZilberPink.ACMCharacter

/-!
# Product readings for a prescribed section

Only equality of outputs matters. The factors are
a reading of a quotient label and a reading of the
residual kernel label. On a scalar wire whose initial
digits are all unread, the quotient factor can be constant.
-/

namespace ZilberPink.DyadicOrbit.Readings

open Set
noncomputable section

variable {E Q : Type} [AddCommGroup E] [AddCommGroup Q]

structure Product (π : E →+ Q) (r : E → E) (σ : Q → E) (c : Q → Q) (d : E → E) : Prop where
  section_eq : Function.RightInverse σ π
  records : ∀ u v, r u = r v ↔ c (π u) = c (π v) ∧ d (u - σ (π u)) = d (v - σ (π v))

theorem IsSplit.product {π : E →+ Q} {r : E → E} (hs : IsSplit π r) :
    ∃ σ c, Product π r σ c id := by
  obtain ⟨σ,c,hσ,hc⟩ := hs
  exact ⟨σ,c,hσ,hc⟩

namespace Scalar

variable {h s : ℕ} (b : ℕ)
local notation "R" => ℤ_[2]

def QuotientReading (h : ℕ) (L : Fin b → ℕ) (D : Submodule R R) (c : Copies s b → Copies s b) : Prop :=
  ∃ π : Copies h b →+ Copies s b, (∀ x, π x = 0 ↔ Kills b D x) ∧
    ∃ σ d, Product π (read b h L) σ c d

theorem quotient_const (hs : s ≤ h) {L : Fin b → ℕ} (hd : ∀ i, 2^s ∣ L i) :
    QuotientReading b h L (multiples R (h-s)) (fun _ : Copies s b => 0) := by
  refine ⟨low b hs,low_ker b hs,lift b h,read b h L,low_lift b hs,fun u v => ?_⟩
  change _ ↔ (0:Copies s b) = 0 ∧ read b h L (high b hs u) = read b h L (high b hs v)
  rw [read_high _ _ hd,read_high _ _ hd]
  simp

end Scalar

end

end ZilberPink.DyadicOrbit.Readings
