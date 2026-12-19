import ZilberPink.AffineMarkers
import ZilberPink.AffinePointPolynomial
import ZilberPink.LegendreAtlas

/-!
# The auxiliary affine open and its Legendre variations
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace AffinePrincipal

open PrimeChart MvPolynomial
variable {d : ℕ} (p : Pol d)

namespace Markers

open Legendre

variable (hp : p ≠ 0)
abbrev base := obj (cut p) (cut_ne p hp)

def incl (x : (base p hp).X) : (obj p hp).X :=
  ⟨x.val,fun h => subset p (back (cut p) x).property (h (nonzero (cut p) x))⟩

theorem regular : (base p hp).M.RegularInCharts (obj p hp).M (incl p hp) := by
  have hs : (model (cut p)).SameCoordinates (model p) (incl p hp) :=
    fun _ => ⟨1,one_ne_zero,(one_smul _ _).symm⟩
  exact hs.regular

theorem range_incl : range (incl p hp) = {x | eval (back p x).val (cut p) ≠ 0} := by
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    exact (back (cut p) u).property
  intro h
  have hx : x.val ∈ part (cut p) := fun h' => h (h' (nonzero p x))
  exact ⟨⟨x.val,hx⟩,rfl⟩

theorem dense : DenseRange (incl p hp) := by
  have h : IsOpen (range (incl p hp)) := by
    rw [range_incl]
    exact (closed_zero p hp (cut p)).isOpen_compl
  exact h.dense (range_nonempty _)

def parameter (a : Index d) : Parameter (base p hp).M where
  f := fun x => eval (back (cut p) x).val (marker p a)
  nonzero x := ((mem_cut p _).mp (back (cut p) x).property a).1
  ne_one x := ((mem_cut p _).mp (back (cut p) x).property a).2
  continuous := (marker p a).continuous_eval.comp (continuous_subtype_val.comp (points (cut p)).symm.continuous)
  analytic _ g hg := by
    have ha := hg.analytic_chart (nonzero (cut p) (g 0))
    exact AnalyticAt.aeval_mvPolynomial (fun i : Fin d => analyticAt_pi_iff.mp ha i.succ) _

end Markers

end AffinePrincipal
end
end ZilberPink.Coordinates
