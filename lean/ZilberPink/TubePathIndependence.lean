import ZilberPink.TubePathUniqueness
import ZilberPink.TubePathReading

/-!
# Independence of the Hodge decomposition from paths and witnesses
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

variable {g h : L.H} {θ δ : Path (D.X y).w z}

private theorem common_exit (he : R.travel L g θ = S.travel L h θ) (p : ℤ) :
    piece E.moving.variation.label (R.output L g θ) p =
      piece E.moving.variation.label (S.output L h θ) p := by
  let k := Path.Homotopic.Quotient.mk (θ.map (D.inclusion y).continuous)
  change g.val.toPath.trans (R.arc.trans k) = h.val.toPath.trans (S.arc.trans k) at he
  rw [← trans_assoc,← trans_assoc] at he
  have hc := cancel_right k he
  have hu : (h * g⁻¹).val.toPath.trans S.arc = R.arc := by
    change (g.val.toPath.symm.trans h.val.toPath).trans S.arc = _
    rw [trans_assoc,← hc,← trans_assoc,symm_trans,refl_trans]
  have ht := R.piece_eq L S (h * g⁻¹) hu θ p
  have hj : L.act h⁻¹ * (L.act (h * g⁻¹) * ClosedFamily.along R.W θ) = R.output L g θ := by
    rw [← mul_assoc,← map_mul,inv_mul_cancel_left]
    rfl
  rw [← hj]
  unfold Arrival.output piece
  rw [columnSpace_mul,columnSpace_mul (L.act h⁻¹)]
  exact congrArg ((L.act h⁻¹).mulVec '' ·) ht

theorem Arrival.independent (he : R.travel L g θ = S.travel L h δ) (p : ℤ) :
    piece E.moving.variation.label (R.output L g θ) p =
      piece E.moving.variation.label (S.output L h δ) p := by
  obtain ⟨u,hu,hv⟩ := R.change_exit L g θ δ
  rw [← hv]
  exact common_exit L R S (hu.trans he) p

end VerticalLift

end Family
end
end ZilberPink.Energy.Characters
