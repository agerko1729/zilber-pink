import ZilberPink.AAHHodge
import ZilberPink.YARealization

/-!
# Ordinary dyadic markings of the geometric pointed system

The normalized ordinary state is the scalar extension
of the same integral action and trace row. A continuous
substitution action on the completion remains an input.
-/

namespace ZilberPink.Coordinates.Variation

open Trace Set Module

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (z : X) (hs : M.Smooth)

include hs in
theorem loopOrder_nondegenerate (u : V.loopOrder z)
    (h : ∀ v, orderTrace (V.integerPiMatrices z) (u * v) = 0) : u = 0 := by
  have hu : V.loopOrderCast z u = 0 := by
    apply V.monodromy_trace_separates hs z (V.loopOrderCast_mem z u)
    rintro _ ⟨γ,rfl⟩
    let a := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
    let v := orderRep (V.integerPiMatrices z) a
    have he : V.loopOrderCast z v = (V.transportChange γ).l := V.loopOrderCast_rep z a
    rw [← he,← map_mul]
    change (∑ i, ((u*v).val i i : ℂ)) = 0
    rw [← Int.cast_sum,show ∑ i, (u*v).val i i = 0 from h v,Int.cast_zero]
  apply Subtype.ext
  ext i j
  exact Int.cast_eq_zero.mp (show (u.val i j : ℂ) = 0 from congrFun (congrFun hu i) j)

namespace SquareSpan

variable {V z hs} (D : V.SquareSpan z hs) (B : Basis (Fin D.s) ℤ (V.loopOrder z))
    {i : Fin D.s} (hi : B i = 1)
    {H Γ : Type} [Group Γ]

include hi in
theorem exists_order_markings (u : H → FundamentalGroup M.Points (M.point z))
    (hu : Subgroup.closure (range u) = ⊤)
    (α : Γ →* MulAut (Completion (FundamentalGroup M.Points (M.point z)))) (hα : ∀ g, Continuous (α g)) :
    let F := FundamentalGroup M.Points (M.point z)
    ∃ (T : Finset F) (b : Fin D.s → T → ℤ) (P : Markings F (Completion F) H (Fin D.s) T Γ)
      (x : P.State), P.ι = eta F ∧ P.u = u ∧ P.α = α ∧ P.e = i ∧ P.w = Subtype.val ∧
      P.b = (fun j a => (b j a : ℤ_[2])) ∧
      (∀ j, ∑ a, b j a • orderRep (V.integerPiMatrices z) a.val = B j) ∧
      P.ordinary x = reduce (Int.castRingHom ℤ_[2]) (D.orderPointed B) ∧
      (Trace.gram (P.ordinary x) P.w P.b).det ≠ 0 ∧
      ∀ a, coefficient (P.ordinary x) i a = ((V.integerPiMatrices z a).trace : ℤ_[2]) := by
  classical
  let F := FundamentalGroup M.Points (M.point z)
  let ρ := V.integerPiMatrices z
  obtain ⟨T,b,hb,hfirst⟩ := basis_words (orderRep ρ) B i hi (orderRep_spans ρ)
  let P : Markings F (Completion F) H (Fin D.s) T Γ :=
    { ι := eta F
      dense := dense_eta F
      u := u
      generates := hu
      α := α
      continuous_α := hα
      e := i
      w := Subtype.val
      b := fun j a => (b j a : ℤ_[2])
      first := fun a ha => hfirst a fun he => ha (by rw [he,Int.cast_zero]) }
  let f := Int.castRingHom ℤ_[2]
  let Y := D.orderPointed B
  have hn : Normalized Y i Subtype.val b := regular_normalized (orderRep ρ) B (orderTrace ρ) hi hb
  obtain ⟨x,hx⟩ := P.exists_state rfl (reduce f Y) (reduce_normalized f hn)
  refine ⟨T,b,P,x,rfl,rfl,rfl,rfl,rfl,rfl,hb,hx,?_,?_⟩
  · rw [hx]
    change (Trace.gram (reduce f Y) Subtype.val (fun j a => f (b j a))).det ≠ 0
    rw [reduce_gram,← RingHom.map_det]
    exact Int.cast_ne_zero.mpr (regular_det_ne_zero (orderRep ρ) B (orderTrace ρ) hb (V.loopOrder_nondegenerate z hs))
  · intro a
    rw [hx]
    calc
      _ = f (coefficient Y i a) := (f.map_vecMul _ _ _).symm
      _ = _ := congrArg f (D.orderPointed_coefficient B hi a)

end SquareSpan
end ZilberPink.Coordinates.Variation
