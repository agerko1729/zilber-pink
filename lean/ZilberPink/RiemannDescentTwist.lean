import ZilberPink.RiemannDescentBack

/-!
# Conjugating controlled orbit functions through a pointed lift
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
namespace Model

variable {P : Finset ℂ} {z : punctured P} {n : ℕ} {M : Model P n}

variable [PathConnectedSpace M.Ω] (u : M.layer z) (hM : M.HasConjugates)

def twist (g : loopStabilizer u) (f : M.Ω → ℂ) (x : M.Ω) : ℂ :=
  g.val.val (f (back u hM g x))

theorem twist_one (f : M.Ω → ℂ) : twist u hM 1 f = f := by
  funext x
  rw [twist,back_one]
  rfl

theorem twist_mul (g k : loopStabilizer u) (f : M.Ω → ℂ) :
    twist u hM (g*k) f = twist u hM g (twist u hM k f) := by
  funext x
  rw [twist,back_mul]
  rfl

def original (i : Fin (n+1)) (x : M.Ω) := M.F.pos x i

theorem controlled_twist (g : loopStabilizer u) (i : Fin (n+1)) :
    M.S.Controlled (twist u hM g (original i)) := by
  have he : twist u hM g (original i) = original i ∘ (pointedArrow u hM g).map := by
    funext x
    rw [Function.comp_apply,← conjugate_back]
    exact (congrFun ((conjugateSpec u hM g).pos _) i).symm
  rw [he]
  exact (pointedArrow u hM g).controlled ((conjugateModel u hM g).F.controlled_pos i)

theorem twist_self (g : loopStabilizer u) (e : M.Conjugate g.val.val M)
    (he : e.map u.val = u.val) (i : Fin (n+1)) : twist u hM g (original i) = original i := by
  funext x
  rw [twist,back_self u hM g e he,original,e.symm.pos]
  exact g.val.val.apply_symm_apply _

theorem twist_zero (g : loopStabilizer u) : twist u hM g (original 0) = original 0 := by
  funext x
  have h := (conjugateSpec u hM g).proj (back u hM g x)
  rw [conjugate_back,Arrow.proj] at h
  exact h.symm

end Model

end
end ZilberPink.RiemannCover
