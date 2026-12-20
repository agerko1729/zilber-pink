import ZilberPink.HiggsGermOrder
import ZilberPink.HiggsGermEnd
import ZilberPink.LieDescentLocal

/-!
# Infinitesimal deformations of a horizontal filtration

The covariant derivative of a matrix representing the
deformation must lower the filtration by at most one.
-/

namespace ZilberPink.Fuchsian.Realization

open Set Matrix Filter Coordinates AffineLine PlaneVariation HiggsGerm EndHodge
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {A F : ℂ → Mat r}
    (C : Realization V A)

def fieldEnd (F : ℂ → Mat r) (x : Space P) := pack (C.bettiEnd F x)

theorem mem_fieldEnd (F : ℂ → Mat r) (x : Space P) (l : ℤ) :
    C.fieldEnd F x ∈ step V.endomorphisms.label (V.endomorphisms.H x x) l ↔
      ∀ p, MapsTo (F (coord x)).mulVec (C.filtration x p) (C.filtration x (p+l)) := by
  let B := C.C x (coord x)
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr (C.det x)
  change pack (C.bettiEnd F x) ∈ step (label V.label) (action (V.H x x)) l ↔ _
  rw [step_iff (V.polarized _ _ (V.covers x)).basis,unpack_pack]
  have he (v) : B.mulVec ((C.bettiEnd F x).mulVec v) = (F (coord x)).mulVec (B.mulVec v) := by
    change B.mulVec ((B⁻¹ * F (coord x) * B).mulVec v) = _
    rw [mulVec_mulVec,mulVec_mulVec,← mul_assoc,← mul_assoc,mul_nonsing_inv _ hu,one_mul]
  constructor
  · rintro h p _ ⟨v,hv,rfl⟩
    exact ⟨_,h p hv,he v⟩
  intro h p v hv
  obtain ⟨y,hy,he'⟩ := h p ⟨v,hv,rfl⟩
  have hh := congrArg B⁻¹.mulVec ((he v).trans he'.symm)
  change B⁻¹.mulVec (B.mulVec _) = B⁻¹.mulVec (B.mulVec y) at hh
  simp only [mulVec_mulVec,nonsing_inv_mul _ hu,one_mulVec] at hh
  rw [← mul_assoc,nonsing_inv_mul _ hu,one_mul] at hh
  rwa [hh]

theorem fieldEnd_near (x : Space P) :
    ∀ᶠ t in 𝓝 (coord x), let y := line P t
      y ∈ V.patch x ∧ ∀ T : ℂ → Mat r, pack ((C.C x t)⁻¹ * T t * C.C x t) =
        (V.endomorphisms.patchMatrix x y).mulVec (C.fieldEnd T y) := by
  have hh := (V.openPatch x x (V.covers x)).and (C.overlap x)
  rw [← line_coord x] at hh
  filter_upwards [(line_curve P).near (coord_notMem x) hh,
    P.finite_toSet.isClosed.isOpen_compl.eventually_mem (coord_notMem x)] with t ht hn
  rw [line_coord] at ht
  let y := line P t
  have hy : coord y = t := coord_line hn
  refine ⟨ht.1,fun T => ?_⟩
  let e := V.transition ht.1 (V.covers y)
  have he : C.C x t = C.C y t * e.v := by
    have hv : C.C y (coord y) * e.v = C.C x (coord y) := ht.2 ht.1
    rwa [hy,eq_comm] at hv
  have hk : V.endomorphisms.patchMatrix x y = action e.l := V.endomorphism_change ht.1 (V.covers y)
  apply (unpackEquiv r).injective
  change unpack (pack ((C.C x t)⁻¹ * T t * C.C x t)) = unpack ((V.endomorphisms.patchMatrix x y).mulVec (C.fieldEnd T y))
  rw [hk,action,unpack_mulVec,fieldEnd,unpack_pack,unpack_pack,bettiEnd,hy,he,
    Matrix.mul_inv_rev,inv_eq_right_inv e.vl,inv_eq_right_inv e.lv]
  simp only [mul_assoc]

def covariant (A F : ℂ → Mat r) (t : ℂ) := deriv F t - A t * F t + F t * A t

theorem infinitesimal_fieldEnd (hf : ∀ t ∉ P, DifferentiableAt ℂ F t)
    (he : ∀ x p, MapsTo (covariant A F (coord x)).mulVec (C.filtration x p) (C.filtration x (p-1))) :
    Infinitesimal V.endomorphisms (C.fieldEnd F) := by
  intro x
  let U : Mat r ≃L[ℂ] Vec (r*r) := (unpackEquiv r).symm.toContinuousLinearEquiv
  let v := fun t => U ((C.C x t)⁻¹ * F t * C.C x t)
  have hd : ∀ᶠ t in 𝓝 (coord x), HasDerivAt v (pack ((C.C x t)⁻¹ * covariant A F t * C.C x t)) t := by
    filter_upwards [C.equation_near x,P.finite_toSet.isClosed.isOpen_compl.eventually_mem (coord_notMem x)] with t ht hn
    have hh : HasDerivAt (fun z => (C.C x z)⁻¹ * F z * C.C x z)
        ((C.C x t)⁻¹ * covariant A F t * C.C x t) t := by
      apply (((inverse_derivative ht.2 ht.1).fun_mul (hf t hn).hasDerivAt).fun_mul ht.2).congr_deriv
      simp only [covariant,mul_add,add_mul,mul_sub,sub_mul,mul_assoc,neg_mul,
        (C.C x t).mul_nonsing_inv (isUnit_iff_ne_zero.mpr ht.1),mul_one]
      abel_nf
      congr 1
      exact add_comm ..
    exact U.hasFDerivAt.comp_hasDerivAt t hh
  refine ⟨v,Complex.analyticAt_iff_eventually_differentiableAt.mpr (hd.mono fun _ h => h.differentiableAt),?_⟩
  filter_upwards [hd,C.fieldEnd_near x] with t ht hk
  let y := line P t
  refine ⟨hk.2 F,?_⟩
  rw [ht.deriv,hk.2 (covariant A F),← V.endomorphisms.transition_step hk.1 (V.covers y)]
  exact ⟨_,(C.mem_fieldEnd _ y _).mpr (by simpa only [← sub_eq_add_neg] using he y),rfl⟩

end
end ZilberPink.Fuchsian.Realization
