import ZilberPink.YRVariation
import ZilberPink.GenericMarking
import ZilberPink.LieNormalizer
import ZilberPink.ProjectivePaths

/-!
# The space of flat flag endomorphisms

Every element preserves the marked flags on a neighborhood.
The space is normalized by algebraic monodromy. If it contains
the generic Lie algebra, every point has orbit rank zero.
-/

namespace ZilberPink.Coordinates

open Set MatrixWords

variable {r : ℕ}

theorem parabolic_cancel_right {a : Fin r → ℤ} {C T B : Mat r}
    (hd : T.det ≠ 0) (hT : T ∈ parabolic a B) (hC : C * T ∈ parabolic a B) : C ∈ parabolic a B := by
  intro p v hv
  let U := stepSpace a B p
  let g := (T.mulVecLin.comp U.subtype).codRestrict U fun x => hT p _ x.property
  have hi : Function.Injective g := by
    intro x y he
    apply Subtype.ext
    have h : T.mulVec x.val = T.mulVec y.val := congrArg Subtype.val he
    have h' := congrArg T⁻¹.mulVec h
    simpa only [Matrix.mulVec_mulVec, T.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hd), Matrix.one_mulVec] using h'
  obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective hi ⟨v,hv⟩
  rw [← show T.mulVec y.val = v from congrArg Subtype.val hy, Matrix.mulVec_mulVec]
  exact hC p _ y.property

namespace Variation

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} (V : Variation M r) (z : X)

def flatFlagSpace : Submodule ℂ (Mat r) where
  carrier := {T | V.FlatFlagGerm z z T}
  zero_mem' := (V.openPatch z z (V.covers z)).mono fun y _ => (parabolicSpace V.label (V.H z y)).zero_mem
  add_mem' hx hy := (hx.and hy).mono fun _ h => (parabolicSpace _ _).add_mem h.1 h.2
  smul_mem' c _ hx := hx.mono fun _ h => (parabolicSpace _ _).smul_mem c h

theorem flatFlagSpace_cancel_right {C T : Mat r} (hd : T.det ≠ 0) (ht : T ∈ V.flatFlagSpace z)
    (hc : C * T ∈ V.flatFlagSpace z) : C ∈ V.flatFlagSpace z :=
  (ht.and hc).mono fun _ h => parabolic_cancel_right hd h.1 h.2

variable [IrreducibleSpace X]

theorem algebraicMonodromy_normalizes_flatFlagSpace (hs : M.Smooth) :
    V.algebraicMonodromy z ⊆ normalizer (V.flatFlagSpace z) := by
  intro A hA
  refine ⟨hA.1, fun T hT => ?_⟩
  have hg : ∀ B ∈ RationalChange.l '' (V.monodromyGroup z : Set (RationalChange r)), B.det ≠ 0 := by
    rintro _ ⟨e,_,rfl⟩
    exact e.det_left_ne_zero
  have hm := affine_mem_span (conjugate_mem_affine hg T hA)
  refine Submodule.span_le.mpr ?_ hm
  rintro _ ⟨_,⟨_,⟨γ,rfl⟩,rfl⟩,rfl⟩
  dsimp only
  rw [Matrix.inv_eq_right_inv (V.transportChange γ).lv]
  exact (V.flatFlagGerm_along hs γ T).mp hT

theorem bracket_mem_flatFlagSpace (hs : M.Smooth) {A T : Mat r} (hA : A ∈ lie (V.algebraicMonodromy z))
    (ht : T ∈ V.flatFlagSpace z) : A * T - T * A ∈ V.flatFlagSpace z := by
  apply commutator_mem_of_lie_normalizer _ ht
  obtain ⟨f,h₀,hf,ha⟩ := hA
  exact ⟨f,h₀,hf.mono fun _ h => V.algebraicMonodromy_normalizes_flatFlagSpace z hs h,ha⟩

theorem domain_zero_of_lie_le_flatFlagSpace (hs : M.Smooth)
    (h : lieSpace (V.rational_genericGroup hs z) ≤ V.flatFlagSpace z) : V.data.a (whole X) = 0 := by
  obtain ⟨x,_,hx⟩ := (V.domain_isGreatest (whole X)).1
  rw [← hx, pointOrbitRank]
  apply Filtered.rank_eq_zero_of_le
  letI := M.pathConnected_points
  let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
  let e := V.transportChange γ
  have he : MapsTo (sandwich e.l e.v) (V.markedGroup x x) (V.genericGroup z) :=
    fun A hA => ⟨x,γ,A,hA,rfl⟩
  have h₁ : sandwich e.l e.v 1 = 1 := by change e.l * 1 * e.v = 1; rw [mul_one, e.lv]
  intro A hA
  have hh := h (sandwich_lie_of_mapsTo he h₁ hA)
  have hx := ProjectiveModel.Near.self ((V.flatFlagGerm_along hs γ A).mpr hh)
  exact hx

end Variation
end ZilberPink.Coordinates
