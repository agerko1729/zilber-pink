import ZilberPink.TubePathArrival
import ZilberPink.TubePathPrefix
import ZilberPink.MUFlags

/-!
# Comparing two realizations whose section paths differ by an element of the lift
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates PathCover Fuchsian Fuchsian.Infinitesimal

namespace Family

variable {B : Type} [TopologicalSpace B] {q r : ℕ} (D : Family B q) {x y : B}

open Arithmetic Trace AffineLine
namespace VerticalLift
variable {D} {V : Variation (model (D.X x).P) r}
    {E : V.MonodromySplit (smooth _) (ClosedFamily.mark (D.X x).w)}
    (L : D.VerticalLift x V E)

open Arcs Path.Homotopic.Quotient

variable (R S : Arrival (E := E) y) {z : punctured (D.X y).P}

theorem Arrival.intertwines (g : L.H) (he : g.val.toPath.trans S.arc = R.arc)
    (a : (D.X y).G) :
    L.act g * R.W.loopMatrices (classicalLine _) (D.X y).w a =
      S.W.loopMatrices (classicalLine _) (D.X y).w a * L.act g := by
  have ht : g * R.incl L a = S.incl L a * g := Subtype.ext (intertwine he _)
  simpa only [map_mul,Arrival.act_incl] using congrArg L.act ht

theorem Arrival.piece_eq (g : L.H) (he : g.val.toPath.trans S.arc = R.arc)
    (θ : Path (D.X y).w z) (p : ℤ) :
    piece E.moving.variation.label (L.act g * ClosedFamily.along R.W θ) p =
      piece E.moving.variation.label (ClosedFamily.along S.W θ) p := by
  let b := ClosedFamily.mark (D.X y).w
  let M := model (D.X y).P
  have hi (γ : Path (M.point b) (M.point b)) :
      L.act g * (R.W.transportChange γ).l = (S.W.transportChange γ).l * L.act g := by
    let δ : D.Loop y := γ.map (classicalLine _).symm.continuous
    have hδ : δ.map (classicalLine _).continuous = γ := by ext; rfl
    rw [← hδ]
    exact R.intertwines L S g he (.fromPath (Path.Homotopic.Quotient.mk δ))
  have h := (Variation.moving_hodge_uniqueness R.repr.1 S.repr.1 R.full S.full (L.act_det g) hi
    (θ.map (classicalLine _).continuous).symm p).1
  rw [R.repr.2.1,S.repr.2.1] at h
  rw [ClosedFamily.along_eq,ClosedFamily.along_eq]
  unfold piece at h ⊢
  rw [columnSpace_mul]
  exact h

end VerticalLift

end Family
end
end ZilberPink.Energy.Characters
