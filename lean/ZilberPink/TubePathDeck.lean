import ZilberPink.TubePathAll
import ZilberPink.TubePathIndependence

/-!
# Equivariance on the based path cover of the total space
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

variable (m : Persistent (E := E)) (u : Cover (D := D) (x := x))

theorem frame_piece (g : L.H) (θ : Path (D.X y).w z) (p : ℤ) :
    piece E.moving.variation.label (L.frame m (R.endpoint L g θ)) p =
      piece E.moving.variation.label (R.output L g θ) p := by
  obtain ⟨t,S,h,w,δ,he,hc⟩ := L.frame_records m (R.endpoint L g θ)
  have ht : t = y := congrArg (fun v : Cover (D := D) (x := x) => (D.projection v.proj)) he
  subst t
  have hw : w = z := Subtype.ext (congrArg (fun v : Cover (D := D) (x := x) => v.proj.val.2) he)
  subst w
  have hk : S.travel L h δ = R.travel L g θ := by
    simpa only [Arrival.endpoint,PathCover.Total.mk.injEq,true_and,heq_eq_eq] using he
  rw [← hc]
  exact S.independent L R hk p

theorem Arrival.deck_endpoint (g h : L.H) (θ : Path (D.X y).w z) :
    deck h.val (R.endpoint L g θ) = R.endpoint L (g * h) θ :=
  congrArg (PathCover.Total.mk _) (trans_assoc h.val.toPath g.val.toPath (D.afterArc R.α θ)).symm

theorem frame_deck (h : L.H) (p : ℤ) :
    (L.act h).mulVec '' piece E.moving.variation.label (L.frame m (deck h.val u)) p =
      piece E.moving.variation.label (L.frame m u) p := by
  obtain ⟨_,R,g,_,θ,he,_⟩ := L.frame_records m u
  rw [← he,R.deck_endpoint,L.frame_piece,L.frame_piece]
  have hu : L.act h * R.output L (g * h) θ = R.output L g θ := by
    unfold Arrival.output
    rw [← mul_assoc,← map_mul,mul_inv_rev,mul_inv_cancel_left]
  unfold piece
  rw [← columnSpace_mul,hu]

end VerticalLift

end Family
end
end ZilberPink.Energy.Characters
