import ZilberPink.AAHOrder
import ZilberPink.AAFPointed
import ZilberPink.YAWordBasis

/-!
# Rank and basis of the loop order

The encoded order is integral and spans the pointed fiber
over the complex numbers. Its rank is the rank of that fiber.
For positive original rank a diagonal entry splits off the
identity over the integers.
-/

namespace ZilberPink.Coordinates.Variation.SquareSpan

open Set Module

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {z : X} {hs : M.Smooth} (D : V.SquareSpan z hs)

noncomputable def orderVector : V.loopOrder z →+ Vec D.s :=
  D.encode.toAddMonoidHom.comp (V.loopOrderCast z).toAddMonoidHom

theorem orderVector_one : D.orderVector 1 = D.seed := by
  change D.encode (V.loopOrderCast z 1) = D.seed
  rw [map_one]
  rfl

theorem orderVector_expansion {ι : Type} [Fintype ι] (B : Basis ι ℤ (V.loopOrder z)) (x : V.loopOrder z) :
    ∑ j, B.repr x j • D.orderVector (B j) = D.orderVector x := by
  simp only [← map_zsmul,← map_sum,B.sum_repr]

theorem orderVector_span {ι : Type} [Fintype ι] (B : Basis ι ℤ (V.loopOrder z)) :
    Submodule.span ℂ (range fun i => D.orderVector (B i)) = ⊤ := by
  let U := Submodule.span ℂ (range fun i => D.orderVector (B i))
  have he (u : V.loopOrder z) : D.orderVector u ∈ U := by
    rw [← D.orderVector_expansion B u]
    exact U.sum_mem fun i _ => U.toAddSubgroup.zsmul_mem (Submodule.subset_span (mem_range_self i)) _
  apply top_unique
  rw [← D.span_pointed]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨γ,rfl⟩
  let a := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
  have hh := he (Trace.orderRep (V.integerPiMatrices z) a)
  change D.encode (V.loopOrderCast z _) ∈ U at hh
  rw [V.loopOrderCast_rep] at hh
  change (D.pointed.transportChange γ).l.mulVec D.seed ∈ U
  rw [D.pointed_seed]
  exact hh

theorem finrank_loopOrder : finrank ℤ (V.loopOrder z) = D.s := by
  letI := (Trace.order_finite_free (V.integerPiMatrices z)).1
  letI := (Trace.order_finite_free (V.integerPiMatrices z)).2
  refine le_antisymm ?_ ?_
  · simpa using LinearMap.finrank_le_finrank_of_injective D.orderEncode_injective
  · simpa using finrank_le_of_span_eq_top (D.orderVector_span (finBasis ℤ (V.loopOrder z)))

theorem exists_orderBasis : Nonempty (Basis (Fin D.s) ℤ (V.loopOrder z)) := by
  letI := (Trace.order_finite_free (V.integerPiMatrices z)).1
  letI := (Trace.order_finite_free (V.integerPiMatrices z)).2
  rw [← D.finrank_loopOrder]
  exact ⟨finBasis ℤ (V.loopOrder z)⟩

theorem exists_orderBasis_first (hr : 0 < r) :
    ∃ (B : Basis (Fin D.s) ℤ (V.loopOrder z)) (i : Fin D.s), i.val = 0 ∧ B i = 1 := by
  classical
  letI := (Trace.order_finite_free (V.integerPiMatrices z)).1
  letI := (Trace.order_finite_free (V.integerPiMatrices z)).2
  let j : Fin r := ⟨0,hr⟩
  let l : V.loopOrder z →ₗ[ℤ] ℤ :=
    { toFun := fun x => x.val j j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨m,B,hB⟩ := Trace.basis_one l (Matrix.one_apply_eq j)
  let e := Fintype.equivFinOfCardEq ((finrank_eq_card_basis B).symm.trans D.finrank_loopOrder)
  let u := e (.inl ())
  let i : Fin D.s := ⟨0,Nat.zero_lt_of_lt u.isLt⟩
  let f := e.trans (Equiv.swap u i)
  have hi : f (.inl ()) = i := Equiv.swap_apply_left u i
  refine ⟨B.reindex f,i,rfl,?_⟩
  rw [Basis.reindex_apply,← hi,Equiv.symm_apply_apply,hB]

end ZilberPink.Coordinates.Variation.SquareSpan
