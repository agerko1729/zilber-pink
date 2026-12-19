import ZilberPink.ZKLoop
import ZilberPink.ZMPower

/-!
# Local monodromy of a polarized integral variation on a punctured line
-/

namespace ZilberPink.Coordinates.AffineLine

open Energy.Hermitian PathCover

variable {P : Finset ℂ} {d : ℕ} (V : Variation (model P) d) (w : punctured P)
    {p : ℂ} {r R : ℝ} {a : FundamentalGroup (punctured P) w}

theorem finiteEnd_quasiUnipotent (hU : finiteEnd p R ⊆ punctured P) (hr : 0 < r) (hr' : r < R)
    (ha : PeripheralLoop (puncturedCover P w) p r a) :
    ∃ m : ℕ, 0 < m ∧ (V.loopMatrices (classicalLine P) w a ^ m - 1) ^ d = 0 :=
  V.quasiUnipotent_of_growth _ _ _ (finiteEnd_power_bound V w hU hr hr' ha)

theorem infinityEnd_quasiUnipotent (hU : infinityEnd R ⊆ punctured P) (hR : 0 < R) (hr : R < r)
    (ha : PeripheralLoop (puncturedCover P w) 0 r a) :
    ∃ m : ℕ, 0 < m ∧ (V.loopMatrices (classicalLine P) w a ^ m - 1) ^ d = 0 :=
  V.quasiUnipotent_of_growth _ _ _ (infinityEnd_power_bound V w hU hR hr ha)

end ZilberPink.Coordinates.AffineLine
