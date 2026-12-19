import ZilberPink.AAHColumns
import ZilberPink.RemarkingTransport
import ZilberPink.MNDescent

/-!
# Re-marking the pointed variation in the exact loop lattice

The inverse column matrix is rational. Conjugation takes
each pointed monodromy matrix and its inverse to integer
matrices because both act by left multiplication in the order.
-/

namespace ZilberPink.Coordinates.Variation.SquareSpan

open Set Module

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {z : X} {hs : M.Smooth} (D : V.SquareSpan z hs)
    (B : Basis (Fin D.s) ℤ (V.loopOrder z))

theorem orderColumns_integral (i j : Fin D.s) : D.orderColumns B i j = (D.orderEncode (B j) i : ℂ) :=
  congrFun (D.orderEncode_cast _) i

private theorem orderColumns_aut (σ : ℂ ≃+* ℂ) : (D.orderColumns B).map σ = D.orderColumns B := by
  ext i j
  change σ (D.orderColumns B i j) = D.orderColumns B i j
  rw [D.orderColumns_integral,map_intCast]

noncomputable def orderChange : RationalChange D.s where
  l := (D.orderColumns B)⁻¹
  v := D.orderColumns B
  lv := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (D.orderColumns_det B))
  vl := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (D.orderColumns_det B))
  l_rat i j := by
    apply rational_of_fixed
    intro σ
    have he : (D.orderColumns B)⁻¹.map σ = ((D.orderColumns B).map σ)⁻¹ :=
      EndHodge.map_inv σ.toRingHom (D.orderColumns_det B)
    rw [D.orderColumns_aut] at he
    exact congrFun (congrFun he i) j
  v_rat i j := ⟨D.orderEncode (B j) i,by rw [Rat.cast_intCast,D.orderColumns_integral]⟩

theorem orderChange_action (a : FundamentalGroup M.Points (M.point z)) :
    (D.orderChange B).act (D.pointed.piMatrices (M.point z) a) = ((D.orderPointed B).P a).map (Int.castRingHom ℂ) := by
  change (D.orderColumns B)⁻¹ * _ * D.orderColumns B = _
  rw [mul_assoc,D.orderColumns_action,← mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (D.orderColumns_det B)),
    one_mul]

theorem orderChange_integral (t : RationalChange D.s) (ht : t ∈ D.pointed.monodromyGroup z) :
    (D.orderChange B * t * (D.orderChange B)⁻¹).integral := by
  let e := D.orderChange B
  have hl (g : RationalChange D.s) (hg : g ∈ D.pointed.monodromyGroup z) (i j : Fin D.s) :
      ∃ c : ℤ, (c : ℂ) = (e * g * e⁻¹).l i j := by
    obtain ⟨γ,rfl⟩ := hg
    let a := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
    exact ⟨(D.orderPointed B).P a i j,congrFun (congrFun (D.orderChange_action B a).symm i) j⟩
  refine ⟨hl t ht,?_⟩
  have hv := hl t⁻¹ ((D.pointed.monodromyGroup z).inv_mem ht)
  rw [show e * t⁻¹ * e⁻¹ = (e * t * e⁻¹)⁻¹ by simp only [mul_inv_rev,inv_inv,mul_assoc],RationalChange.inv_l] at hv
  exact hv

noncomputable def orderLattice : D.pointed.ReferenceLattice z :=
  D.pointed.referenceLattice z (D.orderChange B) (D.orderChange_integral B)

noncomputable def orderVariation : Variation M D.s := (D.orderLattice B).variation hs

theorem orderVariation_action :
    (D.orderVariation B).integerPiMatrices z = (D.orderPointed B).P := by
  apply MonoidHom.ext
  intro a
  have he : (D.orderVariation B).piMatrices (M.point z) a =
      (D.orderChange B).act (D.pointed.piMatrices (M.point z) a) := by
    obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = a at hγ
    subst a
    change (((D.orderLattice B).variation hs).transportChange γ).l = _
    rw [ReferenceLattice.transportChange,ReferenceLattice.marking_self]
    rfl
  have hm := ((D.orderVariation B).integerPiMatrices_cast z a).trans (he.trans (D.orderChange_action B a))
  exact Matrix.ext fun i j => Int.cast_injective (congrFun (congrFun hm i) j)

theorem orderLattice_exact :
    (D.orderLattice B).e.v.mulVec '' range (fun u : Fin D.s → ℤ => fun i => (u i : ℂ)) = range D.orderVector := by
  ext v
  constructor
  · rintro ⟨_,⟨u,rfl⟩,rfl⟩
    obtain ⟨x,rfl⟩ := B.equivFun.surjective u
    exact ⟨x,(D.orderColumns_repr B x).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,mem_range_self (B.equivFun x),D.orderColumns_repr B x⟩

end ZilberPink.Coordinates.Variation.SquareSpan
