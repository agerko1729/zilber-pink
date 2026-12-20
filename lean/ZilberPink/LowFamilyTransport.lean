import ZilberPink.LowFamilySubstitution
import ZilberPink.LowFamilyTraces
import ZilberPink.ClosedFamilyLoops

/-!
# Equivalence of the integer trace tests in plane and projective coordinates
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Arithmetic Trace AffineLine PathCover ClosedFamily
namespace OrdinaryTrace

variable {Γ : Type} {P : Finset ℂ} {r : ℕ} (x : punctured P)

def toLoops : FundamentalGroup (punctured P) x ≃* (model P).Loops (mark x) :=
  MulEquiv.ofBijective (onClassical x) ⟨(show LeftInverse
    (FundamentalGroup.map ⟨(classicalLine P).symm,(classicalLine P).symm.continuous⟩ ((classicalLine P) x))
    (onClassical x) from by
    intro g
    obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
    change FundamentalGroup.fromPath (.mk γ) = g at hγ
    subst g
    have he : (γ.map (classicalLine P).continuous).map (classicalLine P).symm.continuous = γ := by ext t;rfl
    exact congrArg (fun σ => FundamentalGroup.fromPath (.mk σ)) he).injective,onto_classical⟩

def onModel (α : Γ → MulAut (FundamentalGroup (punctured P) x)) (g : Γ) : MulAut ((model P).Loops (mark x)) :=
  (toLoops x).symm.trans ((α g).trans (toLoops x))

theorem plane_iff (V : Variation (model P) r) (α : Γ → MulAut (FundamentalGroup (punctured P) x)) :
    (traceOrbit (onModel x α) (fun g => (V.integerPiMatrices (mark x) g).trace)).Finite ↔
      (traceOrbit α (Energy.Characters.Family.readTrace ∘ V.loopMatrices (classicalLine P) x)).Finite := by
  apply restrict_iff (toLoops x) id injective_id
  · intro g t
    simp only [onModel,MulEquiv.trans_apply,MulEquiv.symm_apply_apply,comp_apply,id_eq]
    symm
    apply Energy.Characters.Family.readTrace_eq
    have h := cast_classical V (α g t)
    change ((V.integerPiMatrices (mark x) (toLoops x (α g t))).map (Int.castRingHom ℂ)) = _ at h
    rw [← h,← AddMonoidHom.map_trace]
    rfl
  rintro f _ g _ h
  funext a
  obtain ⟨t,rfl⟩ := (toLoops x).surjective a
  exact congrFun h t

end OrdinaryTrace
end
end ZilberPink.Coordinates
