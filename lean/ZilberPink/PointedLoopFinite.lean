import ZilberPink.PointedLoopDual
import ZilberPink.AACDeligne
import ZilberPink.MRConjugation

/-!
# Finitely many actual integral monodromy representations in a fixed marking

The marking is normalized by prescribing its positive Hodge metric.
With fixed rank and weight, no fullness assumption is needed.
-/

/-!
## Finiteness of the integral matrix of a loop at a fixed Hodge metric
-/

namespace ZilberPink.Coordinates

open Matrix Set
open scoped ComplexOrder
noncomputable section

variable {A : ModelObj} {z : A.X} {r : ℕ} {V W : Variation A.M r}

namespace Variation

def loopSquare (V : Variation A.M r) (γ : Path (A.M.point z) (A.M.point z)) : ℝ :=
  ((V.transportChange γ).l * V.weilDual z (V.transportChange γ)).trace.re

theorem RationalTransportIso.loopSquare_eq (J : V.RationalTransportIso W) (hw : V.weight = W.weight)
    (γ : Path (A.M.point z) (A.M.point z)) : V.loopSquare γ = W.loopSquare γ := by
  let e := J.change z
  let v := V.transportChange γ
  let w := W.transportChange γ
  have h : e * v * e⁻¹ = w := by rw [show e*v = w*e from J.path γ,mul_assoc,mul_inv_cancel,mul_one]
  have hl : e.act v.l = w.l := congrArg RationalChange.l h
  have hv : e.act v.v = w.v := by
    have hi : e * v⁻¹ * e⁻¹ = w⁻¹ := by rw [← h]; group
    exact congrArg RationalChange.l hi
  let C := torusOperator V.weight V.label (V.H z z) Complex.I
  let D := torusOperator W.weight W.label (W.H z z) Complex.I
  have hB := (V.polarized z z (V.covers z)).basis
  have hC : C.det ≠ 0 := torus_invertible _ _ _ hB (torusOperator_mem _ _ _ hB Complex.I_ne_zero)
  have hE := (W.polarized z z (W.covers z)).basis
  have hD : D.det ≠ 0 := torus_invertible _ _ _ hE (torusOperator_mem _ _ _ hE Complex.I_ne_zero)
  have hF : V.LoopMap W z (sandwich e.l e.v) := by
    intro δ
    have hj : e * V.transportChange δ * e⁻¹ = W.transportChange δ := by
      rw [show e * V.transportChange δ = W.transportChange δ * e from J.path δ,mul_assoc,mul_inv_cancel,mul_one]
    exact congrArg RationalChange.l hj
  let U := V.directSum W hw
  have hu : HodgeSum.block C D ∈ U.genericGroup z := by
    have hh := U.torus_subset_genericGroup z
      (torusOperator_mem _ _ _ (U.polarized z z (U.covers z)).basis Complex.I_ne_zero)
    change torusOperator V.weight (Fin.append V.label W.label) (HodgeSum.block (V.H z z) (W.H z z)) Complex.I ∈ _ at hh
    rw [HodgeSum.torus_block _ _ _ hB hE] at hh
    simpa only [C,D,hw] using hh
  have hi := (U.rational_genericGroup A.smooth z).inv_mem hu
  rw [HodgeSum.block_inv hC hD] at hi
  have hh := (hF.equivariant hw A.smooth hi (V.loop_mem_span z γ.symm)).2
  rw [V.transportChange_symm,RationalChange.inv_l,
    C.nonsing_inv_nonsing_inv (isUnit_iff_ne_zero.mpr hC),D.nonsing_inv_nonsing_inv (isUnit_iff_ne_zero.mpr hD)] at hh
  change e.act (V.weilDual z v) = D⁻¹ * e.act v.v * D at hh
  rw [hv] at hh
  have ht : e.act (v.l * V.weilDual z v) = w.l * W.weilDual z w := by rw [e.act_mul,hl,hh]; rfl
  change (v.l * V.weilDual z v).trace.re = (w.l * W.weilDual z w).trace.re
  rw [← ht,RationalChange.act,trace_mul_comm (e.l * _) e.v,← mul_assoc,e.vl,one_mul]

end Variation
namespace ModelObj

variable (A) (r : ℕ) (w : ℤ) (z : A.X) (H : Mat r)

def basedMetric : Set (Variation A.M r) :=
  {V | V.weight = w ∧ weilForm V.weight V.label (V.Q z) (V.H z z) = H}

theorem finite_based_changes (γ : Path (A.M.point z) (A.M.point z)) :
    ((fun V => V.transportChange γ) '' A.basedMetric r w z H).Finite := by
  by_cases ht : (A.basedMetric r w z H).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp ht,image_empty]
    exact finite_empty
  obtain ⟨V,_,he⟩ := ht
  have hh : H.PosDef := he ▸ weil_posDef (V.polarized z z (V.covers z))
  obtain ⟨S,hS,hs⟩ := A.M.finite_alphabet A.smooth (A.M.point z)
  let e := Homeomorph.refl A.M.Points
  obtain ⟨L,hL,h⟩ := TraceBound.finite_representatives A.smooth e (A.M.point z) r hS hs (A.basedMetric r w z H)
  obtain ⟨c,hc⟩ := ((L.finite_toSet).image (fun U => U.loopSquare γ)).bddAbove
  apply (finite_integral_dual_trace hh c).subset
  rintro _ ⟨U,⟨hu,huH⟩,rfl⟩
  obtain ⟨W,hW,hj⟩ := h U ⟨hu,huH⟩
  obtain ⟨J⟩ := U.rationalIso_of_pointed W e (A.M.point z) A.smooth hj
  have hr := J.loopSquare_eq (hu.trans (hL hW).1.symm) γ
  refine ⟨U.transportChange_integral γ,U.weilDual z (U.transportChange γ),?_,hr.le.trans (hc ⟨W,hW,rfl⟩)⟩
  rw [← huH]
  exact U.dual_weilDual γ

end ModelObj
end
end ZilberPink.Coordinates

/-! ## Finiteness of the representations -/

namespace ZilberPink.Coordinates.ModelObj

open Set
noncomputable section
variable (A : ModelObj) (r : ℕ) (w : ℤ) (z : A.X) (H : Mat r)

theorem finite_based_piMatrices : ((fun V => V.piMatrices (A.M.point z)) '' A.basedMetric r w z H).Finite := by
  obtain ⟨S,hS,hs⟩ := A.M.finite_alphabet A.smooth (A.M.point z)
  letI := hS.to_subtype
  let g := fun (f : FundamentalGroup A.M.Points (A.M.point z) →* Mat r) (a : S) => f a.val
  have hi : Function.Injective g := by
    intro f k h
    apply MonoidHom.ext
    intro a
    have ha : a ∈ Submonoid.closure S := by rw [hs]; trivial
    induction ha using Submonoid.closure_induction with
    | mem a ha => exact congrFun h ⟨a,ha⟩
    | one => rw [map_one,map_one]
    | mul a b _ _ ha hb => rw [map_mul,map_mul,ha,hb]
  let T := fun a : FundamentalGroup A.M.Points (A.M.point z) =>
    (fun V => V.piMatrices (A.M.point z) a) '' A.basedMetric r w z H
  have hT (a) : (T a).Finite := by
    obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
    change FundamentalGroup.fromPath (.mk γ) = a at hγ
    subst a
    apply ((A.finite_based_changes r w z H γ).image RationalChange.l).subset
    rintro _ ⟨V,hV,rfl⟩
    exact ⟨_,⟨V,hV,rfl⟩,rfl⟩
  apply ((Set.Finite.pi' (fun a : S => hT a.val)).preimage hi.injOn).subset
  rintro _ ⟨V,hV,rfl⟩ a
  exact ⟨V,hV,rfl⟩

end
end ZilberPink.Coordinates.ModelObj
