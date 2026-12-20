import ZilberPink.TubePathArrival
import ZilberPink.TubePathPrefix
import ZilberPink.ACAIsometry

/-!
# Reading a polarized frame along a section path followed by a fiber path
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

variable (g : L.H) (θ δ : Path (D.X y).w z)

def Arrival.travel : Arc (D.mark x) (D.inclusion y z) :=
  g.val.toPath.trans (D.afterArc R.α θ)

def Arrival.output := L.act g⁻¹ * ClosedFamily.along R.W θ

theorem Arrival.polarized :
    Polarized 0 E.moving.variation.label (form (E := E)) (R.output L g θ) := by
  have h := R.W.polarized_weilFrame (x := ClosedFamily.mark (D.X y).w) (ClosedFamily.route θ)
  have he : R.W.Q (ClosedFamily.mark (D.X y).w) = form (E := E) := R.repr.2.2.1
  rw [R.repr.1,R.repr.2.1,he] at h
  exact h.transport_isometry (L.rationalChange g⁻¹) (L.isometry g⁻¹)

theorem Arrival.change_exit :
    ∃ k : L.H, R.travel L k δ = R.travel L g θ ∧ R.output L k δ = R.output L g θ := by
  let a : (D.X y).G := .fromPath (Path.Homotopic.Quotient.mk (θ.trans δ.symm))
  let h := R.incl L a
  have hp : h.val.toPath.trans R.arc = R.arc.trans (D.vertical y a).toPath := before_eq R.arc (D.vertical y a)
  let i := D.inclusion y
  have hi : (D.vertical y a).toPath.trans (Path.Homotopic.Quotient.mk (δ.map i.continuous)) = Path.Homotopic.Quotient.mk (θ.map i.continuous) := by
    change (Path.Homotopic.Quotient.mk ((θ.trans δ.symm).map i.continuous)).trans _ = _
    rw [Path.map_trans,← Path.map_symm,mk_trans,mk_symm,trans_assoc]
    erw [symm_trans,trans_refl]
  refine ⟨h * g,?_,?_⟩
  · change (g.val.toPath.trans h.val.toPath).trans (R.arc.trans (Path.Homotopic.Quotient.mk (δ.map i.continuous))) =
      g.val.toPath.trans (R.arc.trans (Path.Homotopic.Quotient.mk (θ.map i.continuous)))
    rw [trans_assoc,← trans_assoc h.val.toPath,hp,trans_assoc R.arc,hi]
    rfl
  have hh : L.act h * ClosedFamily.along R.W θ = ClosedFamily.along R.W δ := by
    rw [show h = R.incl L a from rfl,R.act_incl]
    exact ClosedFamily.along_switch R.W θ δ
  unfold output
  rw [← hh,← mul_assoc,← map_mul,mul_inv_rev,inv_mul_cancel_right]

end VerticalLift

end Family
end
end ZilberPink.Energy.Characters
