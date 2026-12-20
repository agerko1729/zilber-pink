import ZilberPink.AndreParametersDense
import ZilberPink.ArithmeticSpreadDimension
import ZilberPink.UFFiberDimension

/-!
# Sweeping an arithmetic input by closed CM slices

A nonconstant regular parameter has dense image in the Legendre
line. Components over CM parameters are arithmetic, of dimension
one less than the original input, and together Zariski dense in it.
-/

namespace ZilberPink.Coordinates.CMSweep

open Set Function ProjectiveModel Legendre AffineLine
noncomputable section
variable {S B : ModelObj}

def Varies {T : Type} (f : S.X → T) (Z : Subvariety S.X) : Prop :=
  ∃ x ∈ (Z : Set S.X), ∃ y ∈ (Z : Set S.X), f x ≠ f y

theorem Varies.mono {T : Type} {f : S.X → T} {Z Y : Subvariety S.X} (h : Varies f Z) (hz : Z ≤ Y) :
    Varies f Y :=
  let ⟨x,hx,y,hy,hn⟩ := h
  ⟨x,hz hx,y,hz hy,hn⟩

theorem Varies.full {f : S.X → B.X} {Z : Subvariety S.X} (h : Varies f Z)
    (hf : S.M.RegularInCharts B.M f) (hd : sdim (whole B.X) ≤ 1) : hf.imageClosure Z = whole B.X := by
  letI := B.M.t1
  obtain ⟨x,hx,y,hy,hn⟩ := h
  have hl : point (f x) < hf.imageClosure Z := by
    refine lt_of_le_of_ne (singleton_subset_iff.mpr (subset_closure ⟨x,hx,rfl⟩)) ?_
    intro he
    have hh : f y ∈ (hf.imageClosure Z : Set B.X) := subset_closure ⟨y,hy,rfl⟩
    rw [← he] at hh
    exact hn (mem_singleton_iff.mp hh).symm
  have hp := sdim_strictMono B.smooth.1 hl
  have h₀ : 0 ≤ sdim (point (f x)) := Int.natCast_nonneg _
  by_contra he
  have hh := sdim_strictMono B.smooth.1 (lt_of_le_of_ne (le_whole _) he)
  omega

variable (hs : S.M.StableOverAlgebraics) {f : S.X → Space twice}
    (hf : S.M.RegularInCharts (model twice) f)
    (he : ∀ (σ : ArithmeticAut) x, coord (f (hs.act σ x)) = σ (coord (f x)))
include hf he

theorem sweep {Z : Subvariety S.X} (ha : Chow.DefinedOverAlgebraics S.M.chow (Z : Set S.X))
    (hv : Varies f Z) {D : Set S.X} (hd : IsClosed D)
    (hc : ∀ C < Z, sdim Z ≤ sdim C + 1 → Chow.DefinedOverAlgebraics S.M.chow (C : Set S.X) →
      (∀ y ∈ (C : Set S.X), coord (f y) ∈ exceptional) → (C : Set S.X) ⊆ D) :
    (Z : Set S.X) ⊆ D := by
  letI := S.M.t1
  letI := S.M.noetherian
  have hF : hf.imageClosure Z = whole (Space twice) := hv.full (B:=Factors.line) hf (sdim_whole twice).le
  apply hf.subset_closed_of_dense_image Z (H:={x | coord x ∈ exceptional}) (by rw [hF]; exact subset_univ _)
    (fun t _ => Factors.dense_CM_parameters t) hd
  rintro x ⟨hx,hcm⟩
  have hf' := hf.closed_fiberIn Z (f x)
  have hA : Chow.DefinedOverAlgebraics S.M.chow (fiberIn f Z (f x)) := by
    refine hs.defined_of_mapsTo hf' fun σ y ⟨hy,hh⟩ =>
      ⟨(hs.image_eq_of_definedOverAlgebraics ha σ).subset ⟨y,hy,rfl⟩,coord_injective ?_⟩
    rw [he,hh,σ.fix (exceptional_algebraic hcm)]
  obtain ⟨C,hC,hxC⟩ := exists_maximal_inside hf'
    (show (point x : Set S.X) ⊆ fiberIn f Z (f x) from singleton_subset_iff.mpr ⟨hx,rfl⟩)
  have hlt : C < Z := by
    refine lt_of_le_of_ne (fun _ hy => (hC.1 hy).1) ?_
    rintro rfl
    obtain ⟨u,hu,v,hv',hn⟩ := hv
    exact hn ((hC.1 hu).2.trans (hC.1 hv').2.symm)
  have hdim := hf.fiber_dim hC
  rw [hF,sdim_whole] at hdim
  exact hc C hlt (by omega) (hs.component_defined hf' hA hC)
    (fun y hy => by rw [(hC.1 hy).2]; exact hcm) (hxC rfl)

end
end ZilberPink.Coordinates.CMSweep
