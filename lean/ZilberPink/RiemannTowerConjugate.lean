import ZilberPink.RiemannTowerField
import ZilberPink.RiemannFieldArrow
import ZilberPink.RiemannConjugateAny
import ZilberPink.RiemannConjugateCover

/-!
# Transport of a pointed kernel cover to another embedding
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
open Trace

namespace Model

variable {P : Finset ℂ} {n : ℕ} (M : Model P n) (x : M.Ω)

namespace Tower

variable {M x} (T : Tower M x) {σ : baseAut (M.π x)} (h : PointedFixed (M.mark x) σ)
    {N : Model P T.d} (e : T.N.Conjugate σ.val N)

/-- Move the polynomial presentation of the upper level, with the bottom level fixed. -/
def move : Tower M x where
  d := T.d
  N := N
  path := e.path T.u
  u := e.lift σ.property.1 T.u
  A := T.A.conjugate e h.choose
  atMark := by
    apply Subtype.ext
    change (T.A.conjugate e h.choose).map (e.map T.u.val) = x
    rw [Arrow.conjugate_map,show T.A.map T.u.val = x from congrArg Subtype.val T.atMark]
    exact h.choose_spec
  cover := Arrow.cover _

theorem move_realizes {H : Type} [Group H] {ρ : M.fundamental x →* H} (hρ : T.Realizes ρ)
    (β : MulAut (M.fundamental x))
    (hβ : ∀ a, M.projection x (β a) = profiniteAction _ σ (M.projection x a)) :
    (T.move h e).Realizes (ρ.comp β.symm.toMonoidHom) := by
  intro b
  obtain ⟨a,rfl⟩ := β.surjective b
  change N.turn _ (M.projection x (β a)) (e.lift σ.property.1 T.u) = e.lift σ.property.1 T.u ↔
    ρ (β.symm (β a)) = 1
  rw [hβ,β.symm_apply_apply,← matches_profiniteAction _ σ _ _ _ _ e,← hρ a]
  exact (e.lift_injective _).eq_iff

theorem conjugate_joint : (of T.A.joint).Conjugate σ.val (of (T.move h e).A.joint) := by
  let A := T.A.conjugate e h.choose
  have he (y : T.N.Ω) : A.joint.pos (e.map y) = σ.val ∘ T.A.joint.pos y := by
    funext i
    cases i using Fin.cases with
    | zero => exact e.proj y
    | succ i =>
      change Fin.append (N.F.v _) (M.F.v (A.map (e.map y))) i = σ.val (Fin.append (T.N.F.v y) (M.F.v (T.A.map y)) i)
      rw [show A.map (e.map y) = _ from T.A.conjugate_map e h.choose y]
      induction i using Fin.addCases with
      | left i =>
        rw [Fin.append_left,Fin.append_left]
        exact congrFun (e.pos y) i.succ
      | right j =>
        rw [Fin.append_right,Fin.append_right]
        exact congrFun (h.choose.pos _) j.succ
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_,⟨y,rfl⟩,rfl⟩
    exact ⟨_,he y⟩
  rintro _ ⟨y,rfl⟩
  obtain ⟨t,rfl⟩ := e.equiv.surjective y
  exact ⟨_,mem_range_self t,(he t).symm⟩

end Tower

end Model

end
end ZilberPink.RiemannCover
