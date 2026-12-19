import ZilberPink.PeriodSquareFiniteness
import ZilberPink.FFShift
import ZilberPink.CorrespondencePointArithmetic

/-!
# Regular families with image in a nonarithmetic curve
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine

namespace PeriodSquare

variable {T : ModelObj} {f : T.X → Plane} (hf : T.M.RegularInCharts M f)

theorem finiteOptima_map
    (hc : ∀ C : Subvariety Plane, C ≤ hf.imageClosure (whole T.X) → sdim C ≤ 1 →
      pair.data.a C = 2 → ((C : Set Plane) ∩ simultaneous).Finite) :
    (pair.pullback hf).FiniteOptima := by
  refine Variation.finiteOptima_pullback_of_images (A := plane) pair hf fun Y => ?_
  exact (finite_optima_iff _).mpr (hc _ (closure_mono (image_mono (subset_univ _))))

theorem finiteOptima_in_curve {C : Subvariety Plane} (hd : sdim C ≤ 1)
    (hr : ∀ t, f t ∈ (C : Set Plane))
    (h : pair.data.a C = 2 → ((C : Set Plane) ∩ simultaneous).Finite) :
    (pair.pullback hf).FiniteOptima := by
  have he : hf.imageClosure (whole T.X) ≤ C :=
    closure_minimal (image_subset_iff.mpr (fun t _ => hr t)) C.isClosed
  apply finiteOptima_map hf
  intro D hD _ ha
  by_cases hh : D = C
  · subst D
    exact h ha
  have hl : D < C := lt_of_le_of_ne (hD.trans he) hh
  exact (M.finite_proper_curve hd D.isClosed hl.le hl.not_ge).subset inter_subset_left

theorem finiteOptima_nonarithmetic {C : Subvariety Plane} (hd : sdim C ≤ 1)
    (hr : ∀ t, f t ∈ (C : Set Plane)) (hn : ¬ Chow.DefinedOverAlgebraics M.chow C) :
    (pair.pullback hf).FiniteOptima := by
  apply finiteOptima_in_curve hf hd hr
  intro _
  by_contra hi
  exact hn (defined_of_infinite hd hi)

/-- The markings and local bases of the parameter systems may differ
from those inherited by pullback. Only the point ranks enter the transfer. -/
theorem finiteOptima_parameters (P Q : Parameter T.M) (h₁ : ∀ t, P.f t = coord (f t).fst)
    (h₂ : ∀ t, Q.f t = coord (f t).snd) :
    (P.variation.directSum Q.variation rfl).FiniteOptima ↔ (pair.pullback hf).FiniteOptima := by
  let W := P.variation.directSum Q.variation rfl
  have he (x : T.X) : W.pointOrbitRank x - (pair.pullback hf).pointOrbitRank x = 0 := by
    change (P.variation.directSum Q.variation rfl).pointOrbitRank x - _ = 0
    rw [P.pairRank_eq, pair.pullback_pointOrbitRank,pointRank_eq,h₁,h₂,sub_self]
  have hd : W.data.e = (pair.pullback hf).data.e := by
    funext Y
    change W.data.a Y - sdim Y = (pair.pullback hf).data.a Y - sdim Y
    rw [Variation.orbit_shift_of_points he,add_zero]
  change W.FiniteOptima ↔ _
  simp only [Variation.FiniteOptima,hd]

end PeriodSquare
end
end ZilberPink.Legendre
