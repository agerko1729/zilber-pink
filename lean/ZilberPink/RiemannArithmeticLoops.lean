import ZilberPink.RiemannArithmeticModel
import ZilberPink.YAProfinite
import ZilberPink.EnergyPathOrbit

namespace ZilberPink.RiemannCover

open PathCover Function Set Filter
open scoped Topology
noncomputable section

variable {P Q R : Finset ℂ} {n m : ℕ}

open Trace ProfiniteGrp

abbrev Loops {P : Finset ℂ} (z : punctured P) := FundamentalGroup (punctured P) z
abbrev Completed {P : Finset ℂ} (z : punctured P) := Completion (Loops z)

namespace Model

variable (M : Model P n) (z : punctured P)

abbrev layer := ↥(M.π ⁻¹' {z})

instance : Finite (M.layer z) := (M.S.size z).1.to_subtype

def permutes : Loops z →* Equiv.Perm (M.layer z) :=
  letI := basedFiberAction M.S.cover z
  MulAction.toPermHom _ _

theorem permutes_apply (a : Loops z) (y : M.layer z) :
    M.permutes z a y = M.S.cover.monodromy a.toPath y := rfl

local instance : TopologicalSpace (Equiv.Perm (M.layer z)) := ⊥
local instance : DiscreteTopology (Equiv.Perm (M.layer z)) := ⟨rfl⟩

def turn : Completed z →* Equiv.Perm (M.layer z) :=
  (ProfiniteCompletion.lift (P := ProfiniteGrp.of (Equiv.Perm (M.layer z)))
    (GrpCat.ofHom (M.permutes z))).hom.toMonoidHom

theorem turn_eta (a : Loops z) : M.turn z (eta _ a) = M.permutes z a :=
  congrArg (fun f => f.hom a) (ProfiniteCompletion.lift_eta
    (P := ProfiniteGrp.of (Equiv.Perm (M.layer z))) (GrpCat.ofHom (M.permutes z)))

theorem continuous_turn (u : M.layer z) : Continuous (fun a => M.turn z a u) :=
  (continuous_of_discreteTopology (f := fun p : Equiv.Perm (M.layer z) => p u)).comp
    (ProfiniteCompletion.lift (P := ProfiniteGrp.of (Equiv.Perm (M.layer z)))
      (GrpCat.ofHom (M.permutes z))).hom.continuous_toFun

theorem permutes_reaches {u v : M.layer z} (h : Joined u.val v.val) :
    ∃ a, M.permutes z a u = v := by
  letI := basedFiberAction M.S.cover z
  have he : v.val ∈ reachedFiber M.π u.val := ⟨v.property.trans u.property.symm,h⟩
  rw [← orbit_eq_reachedFiber M.S.cover u] at he
  obtain ⟨_,⟨a,rfl⟩,ha⟩ := he
  exact ⟨a,Subtype.ext ha⟩

end Model

end
end ZilberPink.RiemannCover
