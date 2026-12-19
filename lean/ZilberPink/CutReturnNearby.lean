import ZilberPink.CutReturnPackets
import ZilberPink.RegionNearModerate

/-!
# Fine returns after cutting near an exponent-zero tuple
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Coordinates Filter Metric Separation DiskMoments DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q a : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec n}

open SheetReturns Set MvPolynomial RealSampling
variable {m : ℕ} {V : Set (Vec m)} {E : CoeffField} (N : MaximalSystem L u x) (ι : Fin m → Fin n)
    {P : ℕ → Finset (JetRing (n+n))}

theorem cut_returns_nearby [NumberField E] (hV : ArithmeticPiece E V)
    (hx : ∀ᶠ a in (L : Filter ℕ), x a ∘ ι ∈ V) (hu : Tendsto u (L : Filter ℕ) atTop)
    (hP : LowHeightList L u P) (hpos : ∀ᶠ a in (L : Filter ℕ), x a ∈ positive (P a))
    (hm : ∀ i, Moderate L u 0 (fun a => x a i)) {k : ℕ → ℕ} (hk : Subpower L k u) :
    ∃ Q : ℕ → Finset (JetRing (n+n)), LowHeightList L u Q ∧
      (∀ᶠ a in (L : Filter ℕ), x a ∈ positive (Q a) ∧ positive (Q a) ⊆ positive (P a) ∩ ball (x a) ((2:ℝ)^k a)⁻¹) ∧
      N.CutPackets ι E V Q := by
  obtain ⟨Q,hQ,hsub⟩ := RegionNear.exists_low_region hu hm hk hP hpos
  exact ⟨Q,hQ,hsub,N.cut_returns ι hV hx hu hQ (hsub.mono fun _ h => h.1)⟩

end
end ZilberPink.Precision.Locus.MaximalSystem
