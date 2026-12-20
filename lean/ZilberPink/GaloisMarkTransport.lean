import ZilberPink.GaloisFunctionStable
import ZilberPink.AAICompletion

/-! Transport of finite fibers intertwines the completed loop groups at the two endpoints. -/

namespace ZilberPink.RiemannCover

open PathCover Set Function Filter
open scoped Topology
noncomputable section

open Path.Homotopic.Quotient Trace

variable {P : Finset ℂ} {x y : punctured P} {n m : ℕ} (M : Model P n) (γ : Path x y)

def Model.travel : M.layer x → M.layer y := M.S.cover.monodromy (Path.Homotopic.Quotient.mk γ)

theorem Model.travel_surjective : Surjective (M.travel γ) := (M.S.cover.monodromy_bijective _).2

def changeLoops (γ : Path x y) : Loops x →* Loops y :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).toMonoidHom

def changeCompleted (γ : Path x y) : Completed x →* Completed y := completedMap (changeLoops γ)

theorem changeCompleted_surjective : Surjective (changeCompleted γ) :=
  completedMap_surjective _ (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).surjective

theorem Model.travel_turn (a : Completed x) (v : M.layer x) :
    M.travel γ (M.turn x a v) = M.turn y (changeCompleted γ a) (M.travel γ v) := by
  refine closure_minimal ?_ (isClosed_eq
    ((continuous_of_discreteTopology (f:=M.travel γ)).comp (M.continuous_turn x v))
    ((M.continuous_turn y (M.travel γ v)).comp (completedMap_continuous (changeLoops γ)))) (dense_eta _ a)
  rintro _ ⟨g,rfl⟩
  change M.travel γ (M.turn x (eta _ g) v) = M.turn y (completedMap (changeLoops γ) (eta _ g)) (M.travel γ v)
  rw [completedMap_eta,M.turn_eta,M.turn_eta]
  change M.S.cover.monodromy (Path.Homotopic.Quotient.mk γ) (M.S.cover.monodromy g.toPath v) =
    M.S.cover.monodromy ((Path.Homotopic.Quotient.mk γ).symm.trans (g.toPath.trans (Path.Homotopic.Quotient.mk γ))) (M.S.cover.monodromy (Path.Homotopic.Quotient.mk γ) v)
  rw [M.S.cover.monodromy_trans_apply,M.S.cover.monodromy_trans_apply,
    ← M.S.cover.monodromy_trans_apply (Path.Homotopic.Quotient.mk γ) (Path.Homotopic.Quotient.mk γ).symm,trans_symm,M.S.cover.monodromy_refl]
  rfl

theorem Arrow.travel_layer {M : Model P n} {N : Model P m} (H : Arrow M N) (γ : Path x y) (v : M.layer x) :
    H.layer (M.travel γ v) = N.travel γ (H.layer v) :=
  Subtype.ext (monodromy_natural M.S.cover N.S.cover H.continuous H.proj (Path.Homotopic.Quotient.mk γ) v)

end
end ZilberPink.RiemannCover
