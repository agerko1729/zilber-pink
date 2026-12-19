import ZilberPink.YPMonodromy
import ZilberPink.YRLieComparison

/-!
# Flat Lie transport in the moving system
-/

namespace ZilberPink.Coordinates

open Set

variable {r n : ℕ} {X : Type} [TopologicalSpace X] {M : ProjectiveModel X n}

namespace RationalChange

noncomputable def flatEquiv (A : RationalChange r) : Vec r ≃ₗ[ℂ] Vec r where
  toFun := A.l.mulVec
  invFun := A.v.mulVec
  left_inv v := by rw [Matrix.mulVec_mulVec, A.vl, Matrix.one_mulVec]
  right_inv v := by rw [Matrix.mulVec_mulVec, A.lv, Matrix.one_mulVec]
  map_add' := Matrix.mulVec_add _
  map_smul' := Matrix.mulVec_smul _

end RationalChange

namespace Variation

variable (V : Variation M r) (z : X)

noncomputable def loopChange : FundamentalGroup M.Points (M.point z) →* RationalChange r where
  toFun g := g.toPath.lift (fun γ => V.transportChange γ) (fun _ _ h => V.transportChange_homotopic h)
  map_one' := RationalChange.eq_of_left_eq (V.transportChange_refl_l _)
  map_mul' a b := by
    obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
    obtain ⟨δ,hδ⟩ := Path.Homotopic.Quotient.mk_surjective b.toPath
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = a at hγ
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) = b at hδ
    subst a b
    exact V.transportChange_trans δ γ

theorem loopChange_top : (⊤ : Subgroup (FundamentalGroup M.Points (M.point z))).map (V.loopChange z) =
    V.monodromyGroup z := by
  apply le_antisymm
  · rintro _ ⟨g,_,rfl⟩
    obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g at hγ
    subst g
    exact ⟨γ,rfl⟩
  rintro _ ⟨γ,rfl⟩
  exact ⟨.fromPath (Path.Homotopic.Quotient.mk γ),Subgroup.mem_top _,rfl⟩

theorem index_loopChange (L : Subgroup (FundamentalGroup M.Points (M.point z))) [L.FiniteIndex] :
    (L.map (V.loopChange z)).relIndex (V.monodromyGroup z) ≠ 0 := by
  rw [← V.loopChange_top z, Subgroup.relIndex_map_map, top_sup_eq, Subgroup.relIndex_top_right]
  haveI : (L ⊔ (V.loopChange z).ker).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_left
  exact Subgroup.FiniteIndex.index_ne_zero

namespace MonodromySplit

open EndHodge

variable {V z} [IrreducibleSpace X] {hs : M.Smooth} (D : V.MonodromySplit hs z)

theorem transport_preserves_bracket {x y : X} (γ : Path (M.point x) (M.point y)) :
    D.E.PreservesBracket (D.moving.variation.transportChange γ).l := by
  let A := D.moving.variation.transportChange γ
  have he (v : Vec D.s) :
      D.E.adjointMap ℂ (A.l.mulVec v) = A.l * D.E.adjointMap ℂ v * A.v := by
    change unpack ((D.E.structureMatrix.map (Int.castRingHom ℂ)).mulVec (A.l.mulVec v)) =
      A.l * unpack ((D.E.structureMatrix.map (Int.castRingHom ℂ)).mulVec v) * A.v
    rw [D.E.structureMatrix_complex, Matrix.mulVec_mulVec, D.bracketMatrix_transport,
      ← Matrix.mulVec_mulVec, action, unpack_mulVec, Matrix.inv_eq_right_inv A.lv]
  intro u v
  change A.l.mulVec _ = D.E.br ℂ (A.l.mulVec u) (A.l.mulVec v)
  rw [← D.E.adjoint_mulVec, ← D.E.adjoint_mulVec, he, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, mul_assoc, A.vl, mul_one]

end MonodromySplit
end Variation
end ZilberPink.Coordinates
