import ZilberPink.RiemannFieldFixed
import ZilberPink.RiemannArithmeticEquivariant

/-!
# Equations over the same field for the graph of a pointed covering map
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
namespace Arrow

variable {P : Finset ℂ} {z : punctured P} {n m : ℕ} {M : Model P n} {N : Model P m}
    [PathConnectedSpace M.Ω] (H : Arrow M N) (u : M.layer z)

theorem joint_pointed (σ : baseAut z)
    (h : Model.PointedFixed u σ) (k : Model.PointedFixed (H.layer u) σ) :
    Model.PointedFixed (M := Model.of H.joint) u σ := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := k
  have hs : (H.conjugate e f).map = H.map := by
    apply N.S.cover.eq_of_comp_eq (H.conjugate e f).continuous H.continuous
      (funext fun x => ((H.conjugate e f).proj x).trans (H.proj x).symm) u.val
    have hm := H.conjugate_map e f u.val
    rw [he] at hm
    exact hm.trans hf
  have hh (x : M.Ω) : H.joint.pos (e.map x) = σ.val ∘ H.joint.pos x := by
    funext i
    have ha := H.conjugate_map e f x
    rw [hs] at ha
    cases i using Fin.cases with
    | zero => exact e.proj x
    | succ i =>
      change Fin.append (M.F.v _) (N.F.v (H.map (e.map x))) i = σ.val (Fin.append (M.F.v x) (N.F.v (H.map x)) i)
      rw [ha]
      induction i using Fin.addCases with
      | left i =>
        rw [Fin.append_left,Fin.append_left]
        exact congrFun (e.pos x) i.succ
      | right j =>
        rw [Fin.append_right,Fin.append_right]
        exact congrFun (f.pos (H.map x)) j.succ
  have hg : (Model.of H.joint).Conjugate σ.val (Model.of H.joint) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨_,hh x⟩
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := e.equiv.surjective x
    exact ⟨_,mem_range_self y,(hh y).symm⟩
  refine ⟨hg,H.joint.pos_inj ?_⟩
  exact (hg.pos u.val).trans ((hh u.val).symm.trans (congrArg H.joint.pos he))

theorem defined_joint {E : IntermediateField ℚ Kbar}
    (hP : ∀ a ∈ P, IsAlgebraic ℚ a) (hz : IsAlgebraic ℚ z.val) (hE : E.fixingSubgroup ≤ galoisGroup z)
    (h : Model.Defined E u) (k : Model.Defined E (H.layer u)) :
    Model.Defined (M := Model.of H.joint) E u := by
  haveI : PathConnectedSpace (Model.of H.joint).Ω := inferInstanceAs (PathConnectedSpace M.Ω)
  exact Model.defined_of_pointed E _ hP hz hE
    fun σ hs => H.joint_pointed u σ (h.pointed σ hs) (k.pointed σ hs)

end Arrow

end
end ZilberPink.RiemannCover
