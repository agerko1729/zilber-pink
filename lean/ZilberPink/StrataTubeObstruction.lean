import ZilberPink.StrataTubeUniform
import ZilberPink.StrataTubeIndependent

/-!
# All deficient configurations of bounded transcendence degree project to the same small sets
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

theorem AlwaysExceptional.of_rank (h : AlwaysExceptional P) (hr : RankBound P d)
    (a : Vec l) (ha : ∀ i, a i ∈ P) : a ∈ exceptionalTuples d l := by
  obtain ⟨w,hw,hn⟩ := exists_mark P
  obtain ⟨D,_,hf,he⟩ := exists_ordered_envelope P hw hn
  obtain ⟨k,⟨C⟩⟩ := Specialization.exists_chart (numbered P)
  have hk := D.dimension_of_isolates hf he (isolates_chart C)
  exact D.exceptional_tuple (h w hw D) (hk.trans (hr.chart C)) a ha

theorem not_exceptional_of_rank_zero (h : RankBound P 0) : ¬ AlwaysExceptional P := by
  intro he
  have hp := he.of_rank h (numbered P) (fun i => (numbering P i).property)
  rw [(small_exceptionalTuples 0 _).zero] at hp
  exact hp

/-- Countability is simultaneous across all cardinalities of P. -/
theorem countable_deficient_rank_one :
    {P : Finset ℂ | RankBound P 1 ∧ AlwaysExceptional P}.Countable := by
  let G := fun l => (fun a : Vec l => Finset.univ.image a) '' exceptionalTuples 1 l
  have hg (l) : (G l).Countable := ((small_exceptionalTuples 1 l).countable le_rfl).image _
  apply (countable_iUnion hg).mono
  rintro P ⟨hr,hp⟩
  refine mem_iUnion_of_mem P.card ⟨numbered P,?_,numbered_image⟩
  exact hp.of_rank hr _ (fun i => (numbering P i).property)

theorem rank_one_arithmetic_realizations :
    ∃ E : Set (Finset ℂ), E.Countable ∧ ∀ P ∉ E, RankBound P 1 →
      ∀ (r : ℕ) (V : Variation (model P) r), Nonempty (V.MovingLoopRealization (smooth P)) :=
  ⟨_,countable_deficient_rank_one,fun _ he hr _ V => realization_of_not_alwaysExceptional (fun h => he ⟨hr,h⟩) V⟩

end TubeModel
end
end ZilberPink.Coordinates
