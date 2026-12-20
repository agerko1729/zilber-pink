import ZilberPink.StrataTubeFixed
import ZilberPink.StrataTubeImages

/-!
# A single countable set for one moving puncture among arbitrarily many algebraic punctures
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

theorem exists_mark (P : Finset ℂ) : ∃ w : ℂ, IsAlgebraic ℚ w ∧ w ∉ P := by
  obtain ⟨w,hw,⟨A⟩⟩ := envelope_nonempty P
  have ht : (A.F.X A.b).w.val ∉ (A.F.X A.b).P := (A.F.X A.b).w.property
  rw [A.mark,A.center] at ht
  exact ⟨w,hw,ht⟩

theorem exists_dimension_one {t : ℂ} (ht : t ∈ P) (ha : ∀ z ∈ P, z ≠ t → IsAlgebraic ℚ z)
    (hw : IsAlgebraic ℚ w) (hn : w ∉ P) :
    ∃ D : Envelope P w, (Order.height (whole D.T.X)).toNat ≤ 1 := by
  obtain ⟨D,_,hf,he⟩ := exists_ordered_envelope P hw hn
  have h : t ∈ Finset.univ.image (numbered P) := by rw [numbered_image];exact ht
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
  refine ⟨D,D.dimension_one i hf (fun j hj => ?_)⟩
  change IsAlgebraic ℚ ((D.T.M.chart D.j (D.T.M.value D.b) ∘ D.s) j)
  rw [he]
  exact ha _ (numbering P j).property (fun h => hj (numbered_injective (h.trans hi.symm)))

theorem countable_one_parameter :
    ∃ S : Set ℂ, S.Countable ∧ ∀ (P : Finset ℂ) (t : ℂ), t ∈ P →
      (∀ z ∈ P, z ≠ t → IsAlgebraic ℚ z) → t ∉ S → ¬ AlwaysExceptional P := by
  let f := fun a : Vec 1 => a 0
  refine ⟨f '' exceptionalTuples 1 1,((small_exceptionalTuples 1 1).countable le_rfl).image f,?_⟩
  intro P t ht ha hS he
  obtain ⟨w,hw,hn⟩ := exists_mark P
  obtain ⟨D,hd⟩ := exists_dimension_one ht ha hw hn
  exact hS ⟨fun _ => t,D.exceptional_tuple (he w hw D) hd _ (fun _ => ht),rfl⟩

end TubeModel
end
end ZilberPink.Coordinates
