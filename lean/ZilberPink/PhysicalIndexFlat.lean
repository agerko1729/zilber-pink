import ZilberPink.PhysicalIndexTransport
import ZilberPink.GaugeCorrectionRealization

/-!
# The kernel and the image of a comparison are flat

Only the given side of the comparison needs a Betti
realization. Local fundamental matrices on the other
side suffice.
-/

namespace ZilberPink.Fuchsian.Physical

open Matrix Coordinates Filter AffineLine DiskFlow
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {A B F : ℂ → Mat r} {V : Variation (model P) r}

private theorem near_coord {x : Space P} {Q : ℂ → Prop} (h : ∀ᶠ z in 𝓝 (coord x), Q z) :
    (model P).Near x (fun y => Q (coord y)) := by
  refine ⟨0,by simp,{v | Q (v 1)},?_,fun _ _ ht => by simpa using ht⟩
  rw [chart_zero]
  have ha : Continuous (fun v : Vec 2 => v 1) := continuous_apply _
  exact (ha.continuousAt (x := ![1,coord x])).eventually h

theorem mul_injective {T : Mat r} (hd : T.det ≠ 0) : Function.Injective T.mulVec :=
  mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det T).mpr (isUnit_iff_ne_zero.mpr hd))

theorem mul_surjective {T : Mat r} (hd : T.det ≠ 0) : Function.Surjective T.mulVec :=
  fun x => ⟨T⁻¹.mulVec x,by rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),one_mulVec]⟩

private theorem near_comparison {x : Space P} {U W : ℂ → Mat r}
    (hu : ∀ᶠ t in 𝓝 (coord x), Fundamental A U t)
    (hw : ∀ᶠ t in 𝓝 (coord x), Fundamental B W t) (h : Horizontal P A B F) :
    ∃ T : Mat r, (model P).Near x (fun y => (U (coord y)).det ≠ 0 ∧ (W (coord y)).det ≠ 0 ∧
      F (coord y) * U (coord y) = W (coord y) * T) := by
  have hk := connected_germ hu hw
    ((P.finite_toSet.isClosed.isOpen_compl.eventually_mem (coord_notMem x)).mono fun t ht => h t ht)
  let T := (W (coord x))⁻¹ * F (coord x) * U (coord x)
  refine ⟨T,near_coord (Q := fun t => (U t).det ≠ 0 ∧ (W t).det ≠ 0 ∧ F t * U t = W t * T) ?_⟩
  filter_upwards [hu,hw,hk] with t ht hg he
  refine ⟨ht.1,hg.1,?_⟩
  unfold T
  rw [he,connect,mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht.1),mul_one]

variable (C : Realization V A)

def kernel (F : ℂ → Mat r) (x : Space P) : Submodule ℂ (Vec r) := (F (coord x) * C.C x (coord x)).mulVecLin.ker

theorem flat_kernel (h : Horizontal P A B F) (hb : ∀ t ∉ P, AnalyticAt ℂ B t) : V.FlatSpace (kernel C F) := by
  intro x
  obtain ⟨W,_,hW⟩ := exists_fundamental (hb _ (coord_notMem x))
  obtain ⟨T,ht⟩ := near_comparison (C.equation_near x) hW h
  have hk (y : Space P) (hw : (W (coord y)).det ≠ 0)
      (he : F (coord y) * C.C x (coord y) = W (coord y) * T) (v : Vec r) :
      (F (coord y)*C.C x (coord y)).mulVec v = 0 ↔ T.mulVec v = 0 := by
    rw [he,← mulVec_mulVec,← mulVec_zero (W (coord y)),(mul_injective hw).eq_iff,mulVec_zero]
  apply (ht.and (C.overlap x)).mono
  rintro y ⟨⟨_,hw,he⟩,hh⟩ hy v
  change (F (coord y)*C.C y (coord y)).mulVec _ = 0 ↔ (F (coord x)*C.C x (coord x)).mulVec v = 0
  rw [mulVec_mulVec,mul_assoc,hh hy,hk y hw he,hk x ht.self.2.1 ht.self.2.2]

def image (F : ℂ → Mat r) (x : Space P) : Submodule ℂ (Vec r) :=
  (F (coord x)).mulVecLin.range.comap (C.C x (coord x)).mulVecLin

theorem flat_image (h : Horizontal P B A F) (hb : ∀ t ∉ P, AnalyticAt ℂ B t) : V.FlatSpace (image C F) := by
  intro x
  obtain ⟨W,_,hW⟩ := exists_fundamental (hb _ (coord_notMem x))
  obtain ⟨T,ht⟩ := near_comparison hW (C.equation_near x) h
  have hk (y : Space P) (hw : (W (coord y)).det ≠ 0) (hu : (C.C x (coord y)).det ≠ 0)
      (he : F (coord y)*W (coord y) = C.C x (coord y)*T) (v : Vec r) :
      (C.C x (coord y)).mulVec v ∈ (F (coord y)).mulVecLin.range ↔ v ∈ T.mulVecLin.range := by
    have hg (w : Vec r) : (F (coord y)).mulVec ((W (coord y)).mulVec w) = (C.C x (coord y)).mulVec (T.mulVec w) := by
      rw [mulVec_mulVec,mulVec_mulVec,he]
    constructor
    · rintro ⟨u,hv⟩
      obtain ⟨w,rfl⟩ := mul_surjective hw u
      exact ⟨w,mul_injective hu ((hg w).symm.trans hv)⟩
    rintro ⟨w,rfl⟩
    exact ⟨_,hg w⟩
  apply (ht.and (C.overlap x)).mono
  rintro y ⟨⟨hw,hu,he⟩,hh⟩ hy v
  change (C.C y (coord y)).mulVec _ ∈ (F (coord y)).mulVecLin.range ↔
    (C.C x (coord x)).mulVec v ∈ (F (coord x)).mulVecLin.range
  rw [mulVec_mulVec,hh hy,hk y hw hu he,hk x ht.self.1 ht.self.2.1 ht.self.2.2]

end
end ZilberPink.Fuchsian.Physical
