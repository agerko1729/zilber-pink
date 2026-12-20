import ZilberPink.StrataTubeRestrict
import ZilberPink.StrataTubeObstruction
import Mathlib.Combinatorics.Matroid.Rank.ENat

/-!
# All punctures algebraic over a tuple outside the projected exceptional set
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

open AlgebraicIndependent

def generated (a : Vec d) : Set ℂ := (matroid ℚ ℂ).closure (range a)

theorem mem_generated (a : Vec d) (t : ℂ) :
    t ∈ generated a ↔ IsAlgebraic (Algebra.adjoin ℚ (range a)) t := by
  rw [generated,matroid_closure_eq,SetLike.mem_coe,Subalgebra.mem_algebraicClosure]

theorem rankBound_of_generated {a : Vec d} (h : (P : Set ℂ) ⊆ generated a) : RankBound P d := by
  intro b hb hi
  let M := matroid ℚ ℂ
  have hh : M.Indep (range b) := hi.to_subtype_range
  have he : range b ⊆ M.closure (range a) := by rintro _ ⟨i,rfl⟩;exact h (hb i)
  have hd := hh.encard_le_eRk_of_subset he
  rw [M.eRk_closure_eq] at hd
  have ha : (range a).encard ≤ ENat.card (Fin d) := by
    rw [← image_univ,← encard_univ]
    exact encard_image_le _ _
  have hu := hi.injective.encard_range.trans (hd.trans ((M.eRk_le_encard (range a)).trans ha))
  simp only [ENat.card_eq_coe_fintype_card,Fintype.card_fin] at hu
  have ht : d+1 ≤ d := by exact_mod_cast hu
  omega

theorem not_exceptional_of_generated {a : Vec d} (ha : a ∉ exceptionalTuples d d)
    (h : (P : Set ℂ) ⊆ generated a) : ¬ AlwaysExceptional P := by
  intro hp
  let Q := P ∪ Finset.univ.image a
  have he : (Q : Set ℂ) ⊆ generated a := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx|hx
    · exact h hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact (matroid ℚ ℂ).subset_closure (range a) (by simp) (mem_range_self i)
  have hQ : AlwaysExceptional Q := hp.mono Finset.subset_union_left
  exact ha (hQ.of_rank (rankBound_of_generated he) a (fun i =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))

theorem realization_of_generated {a : Vec d} (ha : a ∉ exceptionalTuples d d)
    (h : (P : Set ℂ) ⊆ generated a) {r : ℕ} (V : Variation (model P) r) :
    Nonempty (V.MovingLoopRealization (smooth P)) :=
  realization_of_not_alwaysExceptional (not_exceptional_of_generated ha h) V

end TubeModel
end
end ZilberPink.Coordinates
