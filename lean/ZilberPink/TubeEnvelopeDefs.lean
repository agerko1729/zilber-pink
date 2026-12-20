import ZilberPink.TubeModelTopology
import ZilberPink.LowFamilyConclusion

/-!
# A family of pointed punctured lines over the arithmetic envelope
-/

namespace ZilberPink.Coordinates.TubeModel

open Set Function Energy.Characters RelativeLine Fuchsian.Infinitesimal.Equations.Filtered.Exceptional

/-- The parameter is generic for algebraic equations over the algebraic numbers.
This condition does not imply avoidance of arbitrary small analytic images. -/
structure Envelope (P : Finset ℂ) (w : ℂ) where
  T : ModelObj
  ht : T.M.StableOverAlgebraics
  j : Fin T.n
  s : Fin P.card → Fin T.n
  hj : ∀ z, T.M.rep z j ≠ 0
  b : T.M.Points
  generic : T.M.arithmeticClosure {T.M.value b} = univ
  F : Family T.M.Points P.card
  center : (F.X b).P = P
  mark : ∀ t, (F.X t).w.val = w
  hp : ∀ z, deleted s (T.M.chart j z) = (F.X (T.M.point z)).P
  v : Fin P.card → Site ht
  site : ∀ i z, (v i).value (T.M.point z) = T.M.chart j z (s i)
  injective : ∀ t, Injective (fun i => (v i).value t)
  presents : Presents v F

namespace Envelope

variable {P : Finset ℂ} {w : ℂ} (D : Envelope P w)

theorem stationary : D.F.stationary := fun x y => (D.mark x).trans (D.mark y).symm

theorem arithmeticMark (hw : IsAlgebraic ℚ w) : D.F.arithmeticMark :=
  fun t => (D.mark t).symm ▸ hw

end Envelope
end ZilberPink.Coordinates.TubeModel
