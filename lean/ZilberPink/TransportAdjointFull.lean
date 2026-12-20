import ZilberPink.TransportAdjointSkew
import ZilberPink.TransportAdjointCentroid
import ZilberPink.AANLoopChange
import ZilberPink.NFMonodromy

/-!
# Full monodromy for a transported adjoint representation

A weight-zero variation has full monodromy at the Lie
level if the monodromy Lie algebra contains an injective
alternating adjoint action on the fiber. This applies to
transport of the moving representation to a different
base, with an unrelated polarization and Hodge indices.
-/

namespace ZilberPink.Coordinates.Variation

open Set
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] [IrreducibleSpace X] [IrreducibleSpace T]
    {n m r s : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}

theorem fullMonodromyLie_of_adjoint (W : Variation N s) (hs : N.Smooth) (b : T) (hw : W.weight = 0)
    (ad : Vec s →ₗ[ℂ] Mat s) (hi : Function.Injective ad) (ha : ∀ x y, (ad x).mulVec y = -(ad y).mulVec x)
    (hm : ∀ x, ad x ∈ lie (W.algebraicMonodromy b)) : W.FullMonodromyLie hs b := by
  obtain ⟨D⟩ := W.exists_monodromySplit_smooth hs b
  have he := W.lie_algebraicMonodromy_le hs b
  apply le_antisymm he
  intro A hA
  obtain ⟨B,hB,h⟩ := D.actions_eq A hA
  have hc : A - B = 0 := Arithmetic.skew_adjoint_centralizer ad ha
    (W.polarized b b (W.covers b)).form_unit hi (fun x => W.genericLie_skew b hw (he (hm x)))
    (fun x => h _ (hm x)) (W.genericLie_skew b hw ((lieSpace (W.rational_genericGroup hs b)).sub_mem hA (he hB)))
  rwa [sub_eq_zero.mp hc]

namespace MonodromySplit

variable {V : Variation M r} {hs : M.Smooth} {z : X} (D : V.MonodromySplit hs z)
    {W : Variation N D.s} (ht : N.Smooth) (b : T) (hw : W.weight = 0)
include hw

theorem fullMonodromyLie_of_le (hle : lie (D.moving.variation.algebraicMonodromy z) ⊆ lie (W.algebraicMonodromy b)) :
    W.FullMonodromyLie ht b :=
  W.fullMonodromyLie_of_adjoint ht b hw (D.E.adjointMap ℂ) (D.adjointMap_injective ℂ) D.adjoint_antisymmetric
    (fun x => hle (D.adjointMap_mem_monodromyLie x))

theorem fullMonodromyLie_of_algebraicMonodromy (hle : D.moving.variation.algebraicMonodromy z ⊆ W.algebraicMonodromy b) :
    W.FullMonodromyLie ht b :=
  D.fullMonodromyLie_of_le ht b hw (lieSpace_mono (D.moving.variation.rational_algebraicMonodromy z)
    (W.rational_algebraicMonodromy b) hle)

theorem fullMonodromyLie_of_relIndex (hi : (W.monodromyGroup b).relIndex (D.moving.variation.monodromyGroup z) ≠ 0) :
    W.FullMonodromyLie ht b :=
  D.fullMonodromyLie_of_le ht b hw (lie_matrixClosure_subset (W.rational_algebraicMonodromy b) hi
    (fun _ h => mem_matrixClosure _ h.1))

theorem fullMonodromyLie_of_matrices
    (hm : RationalChange.l '' (D.moving.variation.monodromyGroup z : Set (RationalChange D.s)) ⊆
      RationalChange.l '' (W.monodromyGroup b : Set (RationalChange D.s))) : W.FullMonodromyLie ht b := by
  apply D.fullMonodromyLie_of_algebraicMonodromy ht b hw
  apply matrixClosure_le _ (W.rational_algebraicMonodromy b)
  intro e he
  obtain ⟨f,hf,hf'⟩ := hm (mem_image_of_mem _ he)
  rw [← hf']
  exact mem_matrixClosure _ hf

theorem fullMonodromyLie_of_loops (L : Subgroup (FundamentalGroup M.Points (M.point z))) [L.FiniteIndex]
    (hm : ∀ a ∈ L, ∃ c, (W.loopChange b c).l = (D.moving.variation.loopChange z a).l) :
    W.FullMonodromyLie ht b := by
  apply D.fullMonodromyLie_of_le ht b hw
  apply lie_matrixClosure_subset (W.rational_algebraicMonodromy b) (D.moving.variation.index_loopChange z L)
  rintro _ ⟨⟨a,ha,rfl⟩,_⟩
  obtain ⟨c,hc⟩ := hm a ha
  rw [← hc]
  apply mem_matrixClosure
  rw [← W.loopChange_top b]
  exact ⟨c,Subgroup.mem_top _,rfl⟩

end MonodromySplit
end
end ZilberPink.Coordinates.Variation
