import ZilberPink.HodgePatchesLifting
import ZilberPink.HodgePatchesPropagation
import ZilberPink.HodgeCurveApproach

/-!
# Whole-base geometric orbit criteria at an arithmetic generic point
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}

open FrameTuple FreeCoordinates
variable {h n q : ℕ} {p : Vec (h+r*r)} {C : Specialization.Chart p n}
    {w : Vec h → Space d l} {v : Vec h → Fin l → ℂ} {x : punctured P}

namespace Filtered

open ArithmeticKernel
local notation "k₀" => algebraicClosure ℚ ℂ
variable {a : Fin r → ℤ} {u : ℤ} {e : ℕ}

open BoundaryFamily RealizedFamily
variable {W : Slots d l → Ring h} {Q B : FamilyMatrix h r} {N : Mat r}
    {V : Variation (AffineLine.model P) r} {S : Set (Path x x)} {t : Vec n}

namespace Exceptional

variable {y : Vec (h+r*r)} {z : ℂ}

open ComplexGerms Energy.Characters Separation ProjectionPatches
variable {T : ModelObj} {D : Family T.M.Points q} {b : (D.sheets ℤ).Total}
    {j : Fin T.n} {A : Set (Vec T.n)} {w : Vec T.n} {s : Fin l → Fin T.n} {O : Set (Vec T.n)}

/-- The sheet family may be any character family. The hypothesis
on separated orbits links it to the prescribed Hodge transport. -/
theorem finiteIndex_of_analytic [LocPathConnectedSpace T.M.Points] (ht : T.M.StableOverAlgebraics)
    (hj : T.M.rep (T.M.value b.proj) j ≠ 0) (hw : T.M.chart j (T.M.value b.proj) = w)
    (hg : T.M.arithmeticClosure {T.M.value b.proj} = univ)
    (hx : IsAlgebraic ℚ x.val) (hs : S.Finite) (ho : IsOpen O)
    (hm : w ∈ markedLocus V x S s w O) (ha : ZerosAt (markedLocus V x S s w O) w)
    (hi : SliceIsolation (markedLocus V x S s w O))
    (hd : descentOn V x S s (markedLocus V x S s w O))
    (he : separatedOrbits b j (markedLocus V x S s w O)) : (D.stabilizer b).FiniteIndex :=
  finiteIndex_of_separated ht hj hw hg (analytic_transport hx hs ho hm ha hi hd).2 he

theorem finiteIndex_of_curve [LocPathConnectedSpace T.M.Points] (ht : T.M.StableOverAlgebraics)
    (hj : T.M.rep (T.M.value b.proj) j ≠ 0) (hw : T.M.chart j (T.M.value b.proj) = w)
    (hg : T.M.arithmeticClosure {T.M.value b.proj} = univ)
    (hx : IsAlgebraic ℚ x.val) (hs : S.Finite) (ho : IsOpen O)
    (L : Specialization.Chart w 1) (hm : UncountableGerm (markedLocus V x S s w O) w)
    (he : separatedOrbits b j (markedLocus V x S s w O)) : (D.stabilizer b).FiniteIndex :=
  finiteIndex_of_separated ht hj hw hg (separated_on_curve hx hs ho L hm).2 he

end Exceptional

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
