import ZilberPink.ArithmeticGainFiber
import ZilberPink.CFFamily
import ZilberPink.SPLoci

/-!
# Arithmetic dimension gain outside one proper closed subset

Encode the equations of the subvariety by a fixed coefficient
tuple. The two projections of the envelope of the marked
fiber compare dimension gains for every smaller subvariety.
-/

namespace ZilberPink.Coordinates.ModelObj

open Set ProjectiveModel
noncomputable section

variable {B : ModelObj} (hB : B.M.StableOverAlgebraics) (Y : Subvariety B.X)

theorem generic_dimension_gain :
    ∃ E : Set B.X, IsClosed E ∧ E ⊂ (Y : Set B.X) ∧
      ∀ Z ≤ Y, ¬ (Z : Set B.X) ⊆ E → sdim (hB.envelope Y) - sdim Y ≤ sdim (hB.envelope Z) - sdim Z := by
  obtain ⟨D,R,b,hD,hb,hc,he⟩ := B.exists_coefficient_family Y.isClosed
  let A := D.product B
  have hA : A.M.StableOverAlgebraics := D.M.stableOverAlgebraics_segre B.M hD hB
  let f : A.X → D.X := Product.fst
  let g : A.X → B.X := Product.snd
  let j : B.X → A.X := fun x => ⟨b,x⟩
  have hf : A.M.RegularInCharts D.M f := D.M.regular_fst B.M
  have hg : A.M.RegularInCharts B.M g := D.M.regular_snd B.M
  have hj : B.M.RegularInCharts A.M j := (B.M.regular_const D.M b).segreMk B.M.regular_id
  have hfe (σ : ArithmeticAut) (x : A.X) : f (hA.act σ x) = hD.act σ (f x) :=
    congrArg Product.fst (D.M.act_segre B.M hD hB σ x)
  have hge (σ : ArithmeticAut) (x : A.X) : g (hA.act σ x) = hB.act σ (g x) :=
    congrArg Product.snd (D.M.act_segre B.M hD hB σ x)
  let T := {x : A.X | g x ∈ R (f x)}
  have hT : Chow.DefinedOverAlgebraics A.M.chow T := by
    apply hA.defined_of_mapsTo hc
    intro σ x hx
    change g (hA.act σ x) ∈ R (f (hA.act σ x))
    rw [hfe,hge,←he hB]
    exact mem_image_of_mem _ hx
  let K : Subvariety B.X → Subvariety A.X := fun Z => D.M.productVariety B.M (ZilberPink.point b) Z
  have hK (Z : Subvariety B.X) : (K Z : Set A.X) = j '' (Z : Set B.X) := by
    ext x
    constructor
    · rintro ⟨hx,hy⟩
      exact ⟨x.snd,hy,Product.ext hx.symm rfl⟩
    rintro ⟨u,hu,rfl⟩
    exact ⟨rfl,hu⟩
  have hkf (Z : Subvariety B.X) : hf.imageClosure (K Z) = ZilberPink.point b := by
    refine le_antisymm ?_ ?_
    · exact closure_minimal (image_subset_iff.mpr fun _ h => h.1) (ZilberPink.point b).isClosed
    obtain ⟨x,hx⟩ := Z.isIrreducible.nonempty
    exact singleton_subset_iff.mpr (subset_closure ⟨j x,⟨rfl,hx⟩,rfl⟩)
  have hkg (Z : Subvariety B.X) : hg.imageClosure (K Z) = Z := by
    refine le_antisymm ?_ ?_
    · exact closure_minimal (image_subset_iff.mpr fun _ h => h.2) Z.isClosed
    exact fun x hx => subset_closure ⟨j x,⟨rfl,hx⟩,rfl⟩
  have hkd (Z : Subvariety B.X) : sdim (K Z) = sdim Z := by
    exact (D.M.sdim_productVariety B.M (ZilberPink.point b) Z).trans (by rw [D.point_dim,zero_add])
  let Q := hA.envelope (K Y)
  have hsub : (Q : Set A.X) ⊆ T := by
    apply A.M.arithmeticClosure_minimal hT
    rintro x ⟨hx,hy⟩
    change g x ∈ R (f x)
    rw [show f x = b from hx,hb]
    exact hy
  have heq := hf.dimension_gain_eq_of_fiber hA hD hfe (K Y) (by
    intro x hx h
    rw [hkf] at h
    have hy := hsub hx
    change g x ∈ R (f x) at hy
    rw [show f x = b from h,hb] at hy
    exact ⟨h,hy⟩)
  rw [hkf,hkd] at heq
  let H := hg.exceptional Q
  have hH : IsClosed H := isClosed_closure
  let E := (Y : Set B.X) ∩ j ⁻¹' H
  have hE : E ⊂ (Y : Set B.X) := by
    refine lt_of_le_of_ne inter_subset_left fun hh => (hg.exceptional_lt Q).not_ge ?_
    apply A.M.arithmeticClosure_minimal (hg.exceptional_defined hA hB hge (hA.envelope_defined (K Y)))
    rw [hK]
    exact image_subset_iff.mpr fun _ hx => (hh.ge hx).2
  refine ⟨E,Y.isClosed.inter (hH.preimage hj.continuous),hE,fun Z hZ hn => ?_⟩
  let U := hA.envelope (K Z)
  have hu : U ≤ Q := hA.envelope_le (hA.envelope_defined _) fun x hx => hA.le_envelope _ ⟨hx.1,hZ hx.2⟩
  have hn' : ¬ (U : Set A.X) ⊆ H := fun hh => hn fun x hx => ⟨hZ hx,hh (hA.le_envelope _ ⟨rfl,hx⟩)⟩
  obtain ⟨W,_,hw,_,hd⟩ := hg.liftsDimensions_of_not_subset Q U hu hn' (hg.imageClosure Q)
    (closure_mono (image_mono hu)) le_rfl
  have hd' := hd.trans (sub_le_sub_right ((sdim_strictMono A.smooth.1).monotone hw) _)
  have ht := hf.dimension_gain_envelope hA hD hfe (K Z)
  rw [hkf,hkd] at ht
  unfold U Q at hd'
  rw [hg.imageClosure_envelope hA hB hge,hg.imageClosure_envelope hA hB hge,hkg,hkg] at hd'
  omega

end
end ZilberPink.Coordinates.ModelObj
