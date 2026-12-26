import ZilberPink.AAIPi
import ZilberPink.ArithmeticTraceCurve
import ZilberPink.ArithmeticTransport.CoveringCurves
import ZilberPink.ArithmeticTransport.IntegralExtension

/-!
# The integral action at each algebraic mark

Transport the section action back to the marking at the new point.
It intertwines geometric monodromy and is independent of the path.
-/

/-!
## Simultaneous sections over a pointed arithmetic covering curve

After one restriction at the reference point, every new algebraic mark
costs at most the degree of its normalized chart. The geometric group
and the reference section generate the full restricted group
-/

namespace ZilberPink.Coordinates.CurveAction.IntegralExtension

open RiemannCover ProjectiveModel.CurveProjection Set
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} {h : G.Arithmetic}
    {x y : X} {hy : M.AlgebraicPoint y} {ρ : M.LoopCompletion y →* ZilberPink.Arithmetic.Square ℚ_[2] r}
    (S : IntegralExtension (h.galoisAction hy) ρ)

private theorem absolute_injective : Function.Injective (h.inclusion hy) :=
  Subtype.val_injective.comp Subtype.val_injective

def curveGround : Subgroup GalQ := S.base.map (h.inclusion hy)

theorem curveGround_open : IsOpen (S.curveGround : Set GalQ) := by
  have ho := (isOpen_galoisGroup h.punctures (h.planePoint_algebraic hy)).isOpenMap_subtype_val
  exact (ho.comp (h.isOpen_galoisGroup hy).isOpenMap_subtype_val) _ S.opened

abbrev curveMark (hx : M.AlgebraicPoint x) := S.curveGround ⊓ (h.chartField hx).fixingSubgroup

theorem curveMark_index (hx : M.AlgebraicPoint x) :
    (S.curveMark hx).index ≠ 0 ∧ (S.curveMark hx).index ≤ S.curveGround.index *
      Module.finrank ℚ (IntermediateField.adjoin ℚ (range (M.chart G.j x))) := by
  haveI : IsAlgClosure ℚ Kbar := algebraicClosure.isAlgClosure ℚ ℂ
  haveI : IsGalois ℚ Kbar := ⟨⟩
  haveI := (S.curveMark hx).quotient_finite_of_isOpen
    (S.curveGround_open.inter (h.chartField hx).fixingSubgroup_isOpen)
  haveI : (S.curveMark hx).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine ⟨Subgroup.FiniteIndex.index_ne_zero, ?_⟩
  rw [← Subgroup.relIndex_mul_index (show S.curveMark hx ≤ S.curveGround from inf_le_left), mul_comm]
  exact Nat.mul_le_mul_left _ (h.chart_index hx S.curveGround)

/-- The same arithmetic overgroup works for every mark and every connector. -/
theorem exists_marked_at [IrreducibleSpace X] {a : X} (ha : M.AlgebraicPoint a)
    (S : IntegralExtension (h.galoisAction hy) ρ) :
    ∃ T : IntegralExtension (h.galoisAction hy) ρ, T.curveMark ha = T.curveGround ∧
      ∀ x (hx : M.AlgebraicPoint x), G.MarkedPair x y (T.curveMark hx) := by
  have hf : S.curveMark ha ≤ galoisGroup (G.planePoint y) := by
    rintro _ ⟨⟨g, _, rfl⟩, _⟩
    exact g.val.property
  obtain ⟨L, hL, ho, hm⟩ := h.exists_marked_group hy (S.curveMark ha)
    (S.curveGround_open.inter (h.chartField ha).fixingSubgroup_isOpen) hf
  let K := L.comap (h.inclusion hy)
  have hK : K ≤ S.base := by
    intro g hg
    obtain ⟨k, hk, he⟩ := (hL hg).1
    rwa [absolute_injective he] at hk
  let T := S.restrict K hK (ho.preimage (continuous_subtype_val.comp continuous_subtype_val))
  have ht : T.curveGround = L := by
    apply le_antisymm
    · rintro _ ⟨g, hg, rfl⟩; exact hg
    intro g hg
    obtain ⟨k, _, rfl⟩ := (hL hg).1
    exact ⟨k, hg, rfl⟩
  refine ⟨T, ?_, ?_⟩
  · unfold curveMark
    rw [ht, inf_of_le_left (hL.trans inf_le_right)]
  simpa only [curveMark, ht] using hm

include S in
theorem exists_marked [IrreducibleSpace X] :
    ∃ T : IntegralExtension (h.galoisAction hy) ρ, T.curveMark hy = T.curveGround ∧
      ∀ x (hx : M.AlgebraicPoint x), G.MarkedPair x y (T.curveMark hx) :=
  S.exists_marked_at hy

variable (hx : M.AlgebraicPoint x) (A : G.MarkedPair x y (S.curveMark hx))
    (γ : Path (M.point x) (M.point y))

def atCurve : S.curveMark hx →* S.full :=
  (A.curveSection h hx hy γ).codRestrict _ fun g => by
    obtain ⟨k, hk, he⟩ := g.property.1
    change A.atTarget h hy g ∈ S.base
    rwa [show A.atTarget h hy g = k from absolute_injective he.symm]

theorem continuous_atCurve : Continuous (S.atCurve hx A γ) :=
  (A.continuous_curveSection h hx hy γ).subtype_mk _

theorem atCurve_intertwines (g : S.curveMark hx) (u : M.LoopCompletion x) :
    let B := (S.τ (S.atCurve hx A γ g)).map (algebraMap ℤ_[2] ℚ_[2])
    B * ρ (curveChange γ u) = ρ (curveChange γ (h.galoisAction hx (A.atSource h hx g) u)) * B :=
  S.intertwines (Subtype.ext (A.curveSection_conj h hx hy γ g u))

theorem atCurve_index :
    ((fibreIn _ S.base).range ⊔ (S.atCurve hx A γ).range).index = (S.curveMark hx).relIndex S.curveGround :=
  S.index_of_section (h.inclusion hy) absolute_injective (S.atCurve hx A γ) (fun _ => rfl)

theorem generates_atCurve (he : S.curveMark hx = S.curveGround) :
    (fibreIn _ S.base).range ⊔ (S.atCurve hx A γ).range = ⊤ := by
  apply Subgroup.index_eq_one.mp
  rw [S.atCurve_index, he, Subgroup.relIndex_self]

end
end ZilberPink.Coordinates.CurveAction.IntegralExtension

/-!
## The integral transport carrying the marking at x to the common marking at y
-/

namespace ZilberPink.Coordinates

open ProjectiveModel.CurveProjection Trace
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {x y : X} (V : Variation M r) (γ : Path (M.point x) (M.point y))

namespace Variation

def pathUnit : (Matrix (Fin r) (Fin r) ℤ)ˣ :=
  Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv (V.latticeTransport γ))

theorem pathUnit_cast : (V.pathUnit γ).val.map (Int.castRingHom ℂ) = (V.transportChange γ).l := rfl

private theorem integral_path_intertwines (a : M.Loops x) :
    (V.pathUnit γ).val * V.integerPiMatrices x a =
      V.integerPiMatrices y (FundamentalGroup.fundamentalGroupMulEquivOfPath γ a) * (V.pathUnit γ).val := by
  have hi : Function.Injective (fun A : Matrix (Fin r) (Fin r) ℤ => A.map (Int.castRingHom ℂ)) :=
    fun _ _ he => Matrix.ext fun i j => Int.cast_injective (congrFun (congrFun he i) j)
  apply hi
  dsimp only
  rw [Matrix.map_mul, Matrix.map_mul, pathUnit_cast, integerPiMatrices_cast, integerPiMatrices_cast]
  obtain ⟨δ, hd⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) = a at hd
  subst a
  change (V.transportChange γ).l * (V.transportChange δ).l =
    (V.transportChange (γ.symm.trans (δ.trans γ))).l * (V.transportChange γ).l
  rw [transportChange_trans_mul, transportChange_trans_mul, RationalChange.mul_l, RationalChange.mul_l,
    transportChange_symm_l, mul_assoc, RationalChange.vl, mul_one]

def dyadicTransport : (Matrix (Fin r) (Fin r) ℤ_[2])ˣ :=
  Units.map (Int.castRingHom ℤ_[2]).mapMatrix.toMonoidHom (V.pathUnit γ)

def fieldTransport : (Matrix (Fin r) (Fin r) ℚ_[2])ˣ :=
  Units.map (algebraMap ℤ_[2] ℚ_[2]).mapMatrix.toMonoidHom (V.dyadicTransport γ)

theorem transport_dyadicPi (u : M.LoopCompletion x) :
    (V.fieldTransport γ).val * V.dyadicPi x u = V.dyadicPi y (curveChange γ u) * (V.fieldTransport γ).val := by
  let T := (V.fieldTransport γ).val
  have hc : Continuous (fun u => T * V.dyadicPi x u) := continuous_const.matrix_mul (dyadic_continuous _)
  have hd : Continuous (fun u => V.dyadicPi y (curveChange γ u) * T) :=
    ((dyadic_continuous _).comp (completedMap_continuous _)).matrix_mul continuous_const
  refine completed_ext hc hd ?_ u
  intro a
  have he := congrArg (fun A : Matrix (Fin r) (Fin r) ℤ => A.map (Int.castRingHom ℚ_[2]))
    (V.integral_path_intertwines γ a)
  have ht : T = (V.pathUnit γ).val.map (Int.castRingHom ℚ_[2]) := Matrix.ext fun i j =>
    map_intCast (algebraMap ℤ_[2] ℚ_[2]) ((V.pathUnit γ).val i j)
  simp only [Matrix.map_mul] at he
  simpa only [ht, dyadicPi, curveChange, completedMap_eta, dyadic_eta] using he

end Variation

namespace CurveAction.IntegralExtension

variable {V γ} {P : Finset ℂ} {G : M.CurveProjection P} {h : G.Arithmetic}
    {hy : M.AlgebraicPoint y} (S : IntegralExtension (h.galoisAction hy) (V.dyadicPi y))
    (hx : M.AlgebraicPoint x) (A : G.MarkedPair x y (S.curveMark hx)) (γ : Path (M.point x) (M.point y))

/-- In the given marking at x the section is conjugated by inverse path transport. -/
def localAction : S.curveMark hx →* Matrix (Fin r) (Fin r) ℤ_[2] :=
  (Units.coeHom _).comp ((MulAut.conj (V.dyadicTransport γ)⁻¹).toMonoidHom.comp
    (S.τ.comp (S.atCurve hx A γ)).toHomUnits)

theorem localAction_cast (g : S.curveMark hx) :
    (S.localAction hx A γ g).map (algebraMap ℤ_[2] ℚ_[2]) =
      (V.fieldTransport γ).inv * (S.τ (S.atCurve hx A γ g)).map (algebraMap ℤ_[2] ℚ_[2]) *
        (V.fieldTransport γ).val := by
  change ((V.dyadicTransport γ).inv * S.τ (S.atCurve hx A γ g) * (V.dyadicTransport γ).val).map _ = _
  rw [Matrix.map_mul, Matrix.map_mul]
  rfl

theorem localAction_continuous : Continuous (S.localAction hx A γ) :=
  (continuous_const.matrix_mul (S.continuous.comp (S.continuous_atCurve hx A γ))).matrix_mul continuous_const

theorem localAction_intertwines (g : S.curveMark hx) (u : M.LoopCompletion x) :
    let B := (S.localAction hx A γ g).map (algebraMap ℤ_[2] ℚ_[2])
    B * V.dyadicPi x u = V.dyadicPi x (h.galoisAction hx (A.atSource h hx g) u) * B := by
  let T := V.fieldTransport γ
  have ht (v : M.LoopCompletion x) : T.inv * V.dyadicPi y (curveChange γ v) = V.dyadicPi x v * T.inv := by
    have e := congrArg (fun B => T.inv * B * T.inv) (V.transport_dyadicPi γ v)
    change T.inv * (T.val * _) * T.inv = T.inv * (_ * T.val) * T.inv at e
    rwa [← mul_assoc T.inv, Units.inv_val, one_mul, mul_assoc T.inv, mul_assoc, Units.val_inv, mul_one, eq_comm] at e
  dsimp only
  rw [S.localAction_cast, mul_assoc, V.transport_dyadicPi,← mul_assoc, mul_assoc T.inv,
    S.atCurve_intertwines,← mul_assoc T.inv, ht]
  simp only [mul_assoc, T]

theorem localAction_image (g : S.curveMark hx) :
    ZilberPink.Arithmetic.InClosure ℚ_[2] (Set.range (V.dyadicPi x))
      ((S.localAction hx A γ g).map (algebraMap ℤ_[2] ℚ_[2])) := by
  let T := V.fieldTransport γ
  rw [S.localAction_cast]
  intro d v p hp
  refine S.image (S.atCurve hx A γ g) d (fun i =>
    ((v i).comp (LinearMap.mulRight _ T.val)).comp (LinearMap.mulLeft _ T.inv)) p ?_
  rintro _ ⟨u, rfl⟩
  have he : Function.Surjective (curveChange γ) :=
    completedMap_surjective _ (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).surjective
  obtain ⟨w, rfl⟩ := he u
  refine hp (T.inv * V.dyadicPi y (curveChange γ w) * T.val) ⟨w, ?_⟩
  rw [mul_assoc,← V.transport_dyadicPi,← mul_assoc, Units.inv_val, one_mul]

end CurveAction.IntegralExtension
end
end ZilberPink.Coordinates

/-!
## The marked dyadic action in the local frame is independent of the connector
-/

namespace ZilberPink.Coordinates

open Trace ProjectiveModel.CurveProjection
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {x y : X} (V : Variation M r) (γ δ : Path (M.point x) (M.point y))

namespace Variation

theorem dyadicTransport_change :
    V.dyadicTransport (γ.symm.trans δ) * V.dyadicTransport γ = V.dyadicTransport δ := by
  have he : V.pathUnit (γ.symm.trans δ) * V.pathUnit γ = V.pathUnit δ := by
    apply Units.ext
    have h : ((V.pathUnit (γ.symm.trans δ)).val * (V.pathUnit γ).val).map (Int.castRingHom ℂ) =
        (V.pathUnit δ).val.map (Int.castRingHom ℂ) := by
      rw [Matrix.map_mul, pathUnit_cast, pathUnit_cast, pathUnit_cast, transportChange_trans_mul,
        RationalChange.mul_l, transportChange_symm_l, mul_assoc, RationalChange.vl, mul_one]
    exact Matrix.ext fun i j => Int.cast_injective (congrFun (congrFun h i) j)
  rw [dyadicTransport, dyadicTransport, dyadicTransport,← map_mul, he]

end Variation

namespace CurveAction.IntegralExtension

variable {V γ δ} {P : Finset ℂ} {G : M.CurveProjection P} {h : G.Arithmetic}
    {hy : M.AlgebraicPoint y} (S : IntegralExtension (h.galoisAction hy) (V.dyadicPi y))

theorem restricts_loop (l : Path (M.point y) (M.point y)) :
    S.τ.toHomUnits (fibreIn _ S.base (eta _ (.fromPath (.mk l)))) = V.dyadicTransport l := by
  let a := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)
  have hi : V.integerPiMatrices y a = (V.pathUnit l).val := by
    have e := (V.integerPiMatrices_cast y a).trans (V.pathUnit_cast l).symm
    exact Matrix.ext fun i j => Int.cast_injective (congrFun (congrFun e i) j)
  have he := (S.restricts (eta _ a)).trans (dyadic_eta (V.integerPiMatrices y) a)
  rw [hi] at he
  apply Units.ext
  refine Matrix.ext fun i j => Subtype.ext ?_
  exact (congrFun (congrFun he i) j).trans
    (map_intCast (algebraMap ℤ_[2] ℚ_[2]) ((V.pathUnit l).val i j)).symm

variable (hx : M.AlgebraicPoint x) (A : G.MarkedPair x y (S.curveMark hx))
    (γ δ : Path (M.point x) (M.point y))

theorem localAction_path : S.localAction hx A γ = S.localAction hx A δ := by
  apply MonoidHom.ext
  intro g
  let l := γ.symm.trans δ
  let t := fibreIn (h.galoisAction hy) S.base (eta _ (.fromPath (.mk l)))
  have he : S.atCurve hx A δ g = t * S.atCurve hx A γ g * t⁻¹ :=
    Subtype.ext (A.curveSection_path h hx hy γ δ g)
  have ht : S.τ.toHomUnits t = V.dyadicTransport l := S.restricts_loop l
  have hm := congrArg S.τ.toHomUnits he
  simp only [map_mul, map_inv, ht] at hm
  change ((V.dyadicTransport γ)⁻¹ * S.τ.toHomUnits (S.atCurve hx A γ g) * V.dyadicTransport γ).val =
    ((V.dyadicTransport δ)⁻¹ * S.τ.toHomUnits (S.atCurve hx A δ g) * V.dyadicTransport δ).val
  rw [hm,← V.dyadicTransport_change γ δ]
  simp only [l, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

end CurveAction.IntegralExtension
end
end ZilberPink.Coordinates
