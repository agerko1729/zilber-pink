import ZilberPink.PeriodFactorCurve
import ZilberPink.CommensurableConjugate
import ZilberPink.AAGCurveTransport

/-!
# Monodromy on both sides of the correspondence

The second projection need not be a covering. Its monodromy
image in the curve variation still has finite index.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X T : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {x y : X}

theorem conjugate_monodromy (γ : Path (M.point x) (M.point y)) :
    (V.transportChange γ).conjugateGroup (V.monodromyGroup x) = V.monodromyGroup y := by
  apply le_antisymm
  · rintro _ ⟨_,⟨δ,rfl⟩,rfl⟩
    refine ⟨γ.symm.trans (δ.trans γ),?_⟩
    change V.transportChange _ = V.transportChange γ * V.transportChange δ * (V.transportChange γ)⁻¹
    rw [transportChange_trans_mul,transportChange_trans_mul,transportChange_symm]
  rintro _ ⟨δ,rfl⟩
  rw [RationalChange.mem_conjugateGroup]
  exact ⟨γ.trans (δ.trans γ.symm),by rw [transportChange_trans_mul,transportChange_trans_mul,transportChange_symm]⟩

variable [TopologicalSpace T] {m : ℕ} {N : ProjectiveModel T m} {f g : T → X}
    (hf : N.RegularInCharts M f) (hg : N.RegularInCharts M g) {t u : T}

theorem pullback_index_change (γ : Path (N.point t) (N.point u)) :
    ((V.pullback hf).monodromyGroup u).relIndex (V.monodromyGroup (f u)) =
      ((V.pullback hf).monodromyGroup t).relIndex (V.monodromyGroup (f t)) := by
  rw [← (V.pullback hf).conjugate_monodromy γ,← V.conjugate_monodromy (hf.onPath γ),
    V.pullback_transportChange hf γ,RationalChange.relIndex_conjugateGroup]

theorem index_of_identification {β : Path (M.point (f t)) (M.point (g t))}
    (h : (V.pullback hf).PathIdentification (V.pullback hg) t (V.transportChange β))
    (hi : ((V.pullback hf).monodromyGroup t).relIndex (V.monodromyGroup (f t)) ≠ 0) :
    ((V.pullback hg).monodromyGroup t).relIndex (V.monodromyGroup (g t)) ≠ 0 := by
  let P := V.pullback hf
  let Q := V.pullback hg
  let e := V.transportChange β
  let H := P.identificationLoops Q t e
  haveI : H.FiniteIndex := h.finiteIndex
  let Δ := H.map (P.loopChange t)
  have hd : Δ.relIndex (V.monodromyGroup (f t)) ≠ 0 := Subgroup.relIndex_ne_zero_trans (P.index_loopChange t H) hi
  have he : (e.conjugateGroup Δ).relIndex (V.monodromyGroup (g t)) ≠ 0 := by
    rw [← V.conjugate_monodromy β,e.relIndex_conjugateGroup]
    exact hd
  have hl : e.conjugateGroup Δ ≤ Q.monodromyGroup t := by
    rintro _ ⟨_,⟨a,ha,rfl⟩,rfl⟩
    change e * P.loopChange t a * e⁻¹ ∈ _
    rw [← (P.mem_identificationLoops Q).mp ha,mul_inv_cancel_right,← Q.loopChange_top]
    exact ⟨a,Subgroup.mem_top _,rfl⟩
  exact mt (Subgroup.relIndex_eq_zero_of_le_left hl) he

namespace PeriodCurveFactor

variable {A : ModelObj} {V : Variation A.M r} {z : A.X} {C : A.M.SurjectiveCurve}
    (D : V.PeriodCurveFactor z C) (u : D.projection.sourcePiece.B.X)

theorem index_curve :
    (((V.pullback C.regular).pullback D.projection.regular_right).monodromyGroup u).relIndex
      ((V.pullback C.regular).monodromyGroup (D.projection.right u)) ≠ 0 := by
  let N := D.projection.sourcePiece.B.M
  letI := N.pathConnected_points
  let γ := PathConnectedSpace.somePath (N.point D.t) (N.point u)
  rw [(V.pullback C.regular).pullback_index_change D.projection.regular_right γ,C.monodromyGroup]
  exact V.index_of_identification D.projection.regular_left (C.regular.comp D.projection.regular_right) D.identification
    (D.projection.index_left V D.finite D.t).1

theorem lie_equalities :
    lie ((V.pullback D.projection.regular_left).algebraicMonodromy u) =
      lie (V.algebraicMonodromy (D.projection.left u)) ∧
    lie (((V.pullback C.regular).pullback D.projection.regular_right).algebraicMonodromy u) =
      lie ((V.pullback C.regular).algebraicMonodromy (D.projection.right u)) :=
  ⟨lie_matrixClosure_eq (V.pullback_monodromyGroup_le _ u) (D.projection.index_left V D.finite u).1,
    lie_matrixClosure_eq ((V.pullback C.regular).pullback_monodromyGroup_le _ u) (D.index_curve u)⟩

end PeriodCurveFactor
end ZilberPink.Coordinates.Variation
