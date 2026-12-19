import ZilberPink.RiemannDescentLifts

/-!
# Composition of the canonical pointed lifts
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
namespace Model

variable {P : Finset ℂ} {z : punctured P} {n : ℕ} {M : Model P n}

variable [PathConnectedSpace M.Ω] (u : M.layer z) (hM : M.HasConjugates)

theorem back_mark (g : loopStabilizer u) : back u hM g u.val = u.val := by
  rw [back,pointedArrow_eq,Conjugate.symm_map]

theorem conjugate_back (g : loopStabilizer u) (x : M.Ω) :
    (conjugateSpec u hM g).map (back u hM g x) = (pointedArrow u hM g).map x :=
  Conjugate.map_symm _ _

theorem back_self (g : loopStabilizer u) (e : M.Conjugate g.val.val M)
    (he : e.map u.val = u.val) (x : M.Ω) : back u hM g x = e.symm.map x := by
  let A : Arrow M M := ⟨id,continuous_id,fun _ => rfl⟩
  let B := A.conjugate e (conjugateSpec u hM g)
  have hb : B.map u.val = (conjugateSpec u hM g).map u.val := by
    have eq := A.conjugate_map e (conjugateSpec u hM g) u.val
    rw [he] at eq
    exact eq
  have h := lift_unique u (pointedArrow u hM g) B ((pointedArrow_eq u hM g).trans hb.symm)
  rw [back,h]
  exact Conjugate.symm_map (conjugateSpec u hM g) (e.symm.map x)

theorem back_one (x : M.Ω) : back u hM 1 x = x := by
  rw [back_self u hM 1 (Conjugate.ident M) (Conjugate.map_ident M _)]
  exact Conjugate.map_ident M _

theorem back_mul (g k : loopStabilizer u) (x : M.Ω) :
    back u hM (g*k) x = back u hM k (back u hM g x) := by
  let p := conjugateSpec u hM g
  let q := conjugateSpec u hM k
  let s := conjugateSpec u hM (g*k)
  have t : (conjugateModel u hM k).Conjugate g.val.val (conjugateModel u hM (g*k)) := by
    have ht := q.symm.trans s
    have he : k.val.val.symm.trans (g*k).val.val = g.val.val := by
      ext v
      exact congrArg g.val.val (k.val.val.apply_symm_apply v)
    rwa [he] at ht
  let f := pointedArrow u hM g
  let j := (pointedArrow u hM k).conjugate p t
  let b : Arrow M _ := ⟨j.map ∘ f.map,j.continuous.comp f.continuous,fun y => (j.proj _).trans (f.proj y)⟩
  have hb (y : M.Ω) : b.map y = s.map (back u hM k (back u hM g y)) := by
    change j.map ((pointedArrow u hM g).map y) = _
    rw [← conjugate_back,Arrow.conjugate_map,← conjugate_back]
    exact (q.map_trans t _).symm
  have he := lift_unique u (pointedArrow u hM (g*k)) b (by rw [hb,back_mark,back_mark,pointedArrow_eq])
  rw [back,he,hb,Conjugate.symm_map]

end Model

end
end ZilberPink.RiemannCover
