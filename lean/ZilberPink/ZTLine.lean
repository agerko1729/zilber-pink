import ZilberPink.ZTSystems
import ZilberPink.ZTPunctured

/-!
# Monodromy finiteness on a fixed punctured affine line
-/

namespace ZilberPink.Coordinates.AffineLine

open Set PathCover

variable (P : Finset ℂ) (w : punctured P) (r : ℕ)

theorem finite_VHS_characters :
    (range (fun V : Variation (model P) r => V.pointedCharacter (classicalLine P) w)).Finite := by
  obtain ⟨S, h, hg⟩ := finite_alphabet P w
  exact TraceBound.finite_characters (smooth P) (classicalLine P) w r h hg

theorem finite_rational_systems : ∃ L : Finset (Variation (model P) r), ∀ V : Variation (model P) r,
    ∃ W ∈ L, Nonempty (V.RationalTransportIso W) := by
  obtain ⟨a, ha⟩ := P.exists_notMem
  let z : punctured P := ⟨a,ha⟩
  obtain ⟨S, h, hg⟩ := finite_alphabet P z
  exact TraceBound.finite_systems (smooth P) (classicalLine P) z r h hg

end ZilberPink.Coordinates.AffineLine
