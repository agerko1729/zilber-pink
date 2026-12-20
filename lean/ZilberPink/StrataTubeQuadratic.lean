import ZilberPink.StrataTubeAdjoin
import ZilberPink.QuadraticSlicePoles
import ZilberPink.QuadraticSliceMonodromy

/-!
# An arithmetic realization on a quadratic slice through a prescribed point
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Energy.Characters AffineLine TubeModel

open Fuchsian.Infinitesimal.Equations Fuchsian.Infinitesimal.Equations.Filtered.Exceptional
open LowerDimension
namespace TubeModel

variable {k n l q d : ℕ} {P : Finset ℂ} {w : ℂ} (D : Envelope P w)

open AffinePrincipal PathCover.QuadraticSlice
variable {p : PrimeChart.Pol (d+1)} (hp : p ≠ 0) {a : Vec k}
    (ha : ∀ i, p.coeff i ∈ generated a) (x : AffinePrincipal.region p)

include hp ha in
theorem exists_good_curve (hx : Fin.append a x.val ∉ exceptionalTuples (k+(d+1)) (k+(d+1))) :
    ∃ (P : Finset ℂ) (f : Space P → (AffinePrincipal.obj p hp).X) (hf : (AffineLine.model P).RegularInCharts (AffinePrincipal.obj p hp).M f),
      into p x ∈ range f ∧ ¬ AlwaysExceptional P ∧
        ∀ t, Surjective (FundamentalGroup.map hf.onPoints t) := by
  obtain ⟨q,u,N,hq,hu,_,hl⟩ := exists_slices hp
  obtain ⟨n,hn⟩ := exists_nat_gt ‖x.val‖
  let m := max N n
  let c := (m : ℂ) • u
  let b := endTerm q c x
  let P := poles q c b
  let A := Fin.append a x.val
  let K := tupleField A
  have hb₁ (i) : IsAlgebraic K (p.coeff i) :=
    (mem_generated_field _ _).mp (generated_append a x.val (ha i))
  have hq₁ (i) : IsAlgebraic K (q.val i) := (mem_generated_field _ _).mp (alg_mem_generated A (hq i))
  have hu₁ (i) : IsAlgebraic K (u i) := (mem_generated_field _ _).mp (alg_mem_generated A (hu i))
  have hc (i) : IsAlgebraic K (c i) := by
    apply mem_algebraicClosure_iff.mp
    exact (algebraicClosure K ℂ).mul_mem (natCast_mem _ _) (mem_algebraicClosure_iff.mpr (hu₁ i))
  have hb (i) : IsAlgebraic K (b i) := by
    have ht := (mem_generated_field _ _).mp (generated_append_right a x.val i)
    exact (ht.isIntegral.sub ((hq₁ i).isIntegral.add (hc i).isIntegral)).isAlgebraic
  have hP : (P : Set ℂ) ⊆ generated A := fun t ht =>
    (mem_generated_field _ _).mpr (algebraic_poles q c b K hb₁ hq₁ hc hb t ht)
  exact ⟨P,mapPlane q c b,regular q c b,⟨_,mapPlane_one q c x⟩,not_exceptional_of_generated hx hP,
    hl x m (le_max_left _ _) (hn.le.trans (Nat.cast_le.mpr (le_max_right _ _)))⟩

end TubeModel
end
end ZilberPink.Coordinates
