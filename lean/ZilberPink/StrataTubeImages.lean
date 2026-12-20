import ZilberPink.TubeExceptionalMatch

/-!
# One exceptional set for all coordinate projections of all parameter families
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

theorem small_mono {A : Set (Vec n)} (h : Small k A) (hd : k ≤ d) : Small d A := by
  induction h with
  | image h hf => exact Small.image (lt_of_lt_of_le h hd) hf
  | subset _ hs ih => exact ih.subset hs
  | union _ ih => exact Small.union ih

/-- The source arity is unbounded. There are only countably many
ways to forget or repeat coordinates across all arities. -/
def exceptionalTuples (d l : ℕ) : Set (Vec l) :=
  ⋃ (n : ℕ) (k : Fin (d+1)) (s : Fin l → Fin n), (fun x => x ∘ s) '' lowTuples n k.val

theorem small_exceptionalTuples (d l : ℕ) : Small d (exceptionalTuples d l) := by
  refine Small.union fun n => Small.union fun k => Small.union fun s => ?_
  apply (small_mono (small_lowTuples k.val) (Nat.lt_succ_iff.mp k.isLt)).project
  intro x
  exact analyticAt_pi_iff.mpr fun i => (ContinuousLinearMap.proj (R := ℂ) (s i)).analyticAt x

theorem mem_exceptionalTuples {x : Vec n} (hx : x ∈ lowTuples n k) (hk : k ≤ d) (s : Fin l → Fin n) :
    x ∘ s ∈ exceptionalTuples d l :=
  mem_iUnion_of_mem n (mem_iUnion_of_mem ⟨k,Nat.lt_succ_of_le hk⟩ (mem_iUnion_of_mem s (mem_image_of_mem _ hx)))

theorem Envelope.exceptional_tuple (hy : D.b ∈ Family.exceptionalParameters D.T D.j)
    (hd : (Order.height (whole D.T.X)).toNat ≤ d) (a : Vec l) (ha : ∀ i, a i ∈ P) :
    a ∈ exceptionalTuples d l := by
  have he (i) : ∃ j, D.T.M.chart D.j (D.T.M.value D.b) j = a i := by
    have h := ha i
    rw [← (D.hp (D.T.M.value D.b)).trans D.center] at h
    obtain ⟨j,_,h⟩ := Finset.mem_image.mp h
    exact ⟨D.s j,h⟩
  choose s hs using he
  have h := mem_exceptionalTuples hy hd s
  rw [show D.T.M.chart D.j (D.T.M.value D.b) ∘ s = a from funext hs] at h
  exact h

end TubeModel
end
end ZilberPink.Coordinates
