import ZilberPink.SpreadData
import ZilberPink.SpreadOpen
import ZilberPink.SPLoci

/-!
# Dimension and regularity along the marked fiber

Use the arithmetic envelope of the fiber as total space. Its
dimension is at least the sum of the two dimensions by the
exceptional-set estimate. Collision tests give the reverse
bound and local sections even at special points of the fiber.
-/

namespace ZilberPink.Coordinates.Spread.Data

open Set ProjectiveModel

variable {A : ModelObj} {z : A.X} (D : Data A z)

noncomputable abbrev B := D.P.D.product A.ambient

theorem stable : D.B.M.StableOverAlgebraics :=
  D.P.D.M.stableOverAlgebraics_segre A.ambient.M D.P.stable A.ambient_stable

def proj : D.B.X → D.P.D.X := Product.fst

theorem proj_regular : D.B.M.RegularInCharts D.P.D.M D.proj := D.P.D.M.regular_fst A.ambient.M

theorem proj_equivariant (σ : ArithmeticAut) (x : D.B.X) :
    D.proj (D.stable.act σ x) = D.P.stable.act σ (D.proj x) :=
  congrArg Product.fst (D.P.D.M.act_segre A.ambient.M D.P.stable A.ambient_stable σ x)

noncomputable def i (x : A.X) : D.B.X := ⟨D.P.b,A.intoAmbient x⟩

theorem i_regular : A.M.RegularInCharts D.B.M D.i :=
  (A.M.regular_const D.P.D.M D.P.b).segreMk A.regular_intoAmbient

theorem i_injective : Function.Injective D.i :=
  fun _ _ h => A.isEmbedding_intoAmbient.injective (congrArg Product.snd h)

def C := D.P.stable.envelope (ZilberPink.point D.P.b)

noncomputable def Z := D.i_regular.imageClosure (whole A.X)

noncomputable def Y := D.stable.envelope D.Z

theorem mem_C : D.P.b ∈ (D.C : Set D.P.D.X) := D.P.stable.le_envelope _ rfl

theorem mem_Z (x : A.X) : D.i x ∈ (D.Z : Set D.B.X) := subset_closure ⟨x,mem_univ _,rfl⟩

theorem mem_Y (x : A.X) : D.i x ∈ (D.Y : Set D.B.X) := D.stable.le_envelope _ (D.mem_Z x)

theorem mem_U (x : A.X) : D.i x ∈ D.U := ((D.fiber _).mpr (mem_range_self x)).1

theorem Y_subset : (D.Y : Set D.B.X) ⊆ D.H := by
  apply D.B.M.arithmeticClosure_minimal (D.stable.defined_of_mapsTo D.closedH D.stableH)
  exact closure_minimal (by rintro _ ⟨x,_,rfl⟩; exact ((D.fiber _).mpr (mem_range_self x)).2) D.closedH

theorem proj_Z : D.proj_regular.imageClosure D.Z = ZilberPink.point D.P.b := by
  have ht : (D.Z : Set D.B.X) ⊆ D.proj ⁻¹' {D.P.b} :=
    closure_minimal (by rintro _ ⟨x,_,rfl⟩; rfl) (isClosed_singleton.preimage D.proj_regular.continuous)
  exact le_antisymm (closure_minimal (image_subset_iff.mpr ht) isClosed_singleton)
    (singleton_subset_iff.mpr (subset_closure ⟨D.i z,D.mem_Z z,rfl⟩))

theorem proj_Y : D.proj_regular.imageClosure D.Y = D.C := by
  rw [Y,D.proj_regular.imageClosure_envelope D.stable D.P.stable D.proj_equivariant,D.proj_Z]
  rfl

theorem mapsTo : MapsTo D.proj (D.Y : Set D.B.X) (D.C : Set D.P.D.X) := by
  rw [← D.proj_Y]
  exact fun _ h => subset_closure (mem_image_of_mem D.proj h)

theorem dimension_le : sdim D.C + sdim (whole A.X) ≤ sdim D.Y := by
  have ht := D.proj_regular.dimension_gain_envelope D.stable D.P.stable D.proj_equivariant D.Z
  rw [D.proj_Z,D.P.D.point_dim] at ht
  have hz := D.i_regular.sdim_imageClosure_eq_of_injOn (whole A.X) D.i_injective.injOn
  change sdim D.C - 0 ≤ sdim D.Y - sdim D.Z at ht
  change sdim D.Z = _ at hz
  omega

theorem good_base : D.P.b ∈ D.P.D.M.goodCoordinates D.C (Order.height D.C).toNat :=
  D.P.stable.goodCoordinates_of_generic rfl

def splitOpen : Set D.B.X :=
  D.P.splitCoordinates A.ambient (D.Y : Set D.B.X) (Order.height D.C).toNat (Order.height (whole A.X)).toNat

theorem open_splitOpen : IsOpen D.splitOpen := D.P.open_splitCoordinates A.ambient _ _ _

theorem invariant_splitOpen (σ : ArithmeticAut) : MapsTo (D.stable.act σ) D.splitOpen D.splitOpen :=
  D.P.mapsTo_splitCoordinates A.ambient A.ambient_stable (D.stable.mapsTo_envelope D.Z) _ _ σ

theorem mem_split (x : A.X) : D.i x ∈ D.splitOpen := by
  apply D.P.splitCoordinates_of_open A.ambient D.openU (D.mem_U x)
  apply D.P.split_product A.ambient A.ambient_stable A.ambient_projective.classicallyCompact
    D.pairs D.good_base (A.intoAmbient_coordinates.goodCoordinates A.smooth.2 x)
    (D.openU.isLocallyClosed.inter D.Y.isClosed.isLocallyClosed)
    (fun σ _ h => ⟨D.stableU σ h.1,D.stable.mapsTo_envelope _ σ h.2⟩) (fun _ h => D.mapsTo h.2)
  rintro ⟨t,y⟩ ⟨hu,hy⟩ he
  change t = D.P.b at he
  subst t
  exact (D.fiber _).mp ⟨hu,D.Y_subset hy⟩

theorem dimension : (Order.height D.Y).toNat = (Order.height D.C).toNat + (Order.height (whole A.X)).toNat := by
  have h := D.dimension_le
  have h' := D.B.M.height_le_of_goodCoordinates (D.mem_Y z) (D.P.splitCoordinates_good A.ambient (D.mem_split z))
  unfold sdim at h
  omega

theorem splitOpen_good : D.splitOpen ⊆ D.B.M.goodCoordinates D.Y (Order.height D.Y).toNat := by
  rw [D.dimension]
  exact D.P.splitCoordinates_good A.ambient

def sectionMap (t : D.P.D.X) : D.B.X := ⟨t,D.mark t⟩

theorem section_regular : D.P.D.M.RegularInCharts D.B.M D.sectionMap := D.P.D.M.regular_id.segreMk D.regular

theorem section_equivariant (σ : ArithmeticAut) (t : D.P.D.X) :
    D.sectionMap (D.P.stable.act σ t) = D.stable.act σ (D.sectionMap t) := by
  refine Eq.trans ?_ (D.P.D.M.act_segre A.ambient.M D.P.stable A.ambient_stable σ (D.sectionMap t)).symm
  exact Product.ext rfl (D.equivariant _ _)

theorem section_center : D.sectionMap D.P.b = D.i z := Product.ext rfl D.center

theorem section_mapsTo : MapsTo D.sectionMap (D.C : Set D.P.D.X) (D.Y : Set D.B.X) := by
  have hd : Chow.DefinedOverAlgebraics D.P.D.M.chow (D.sectionMap ⁻¹' (D.Y : Set D.B.X)) := by
    apply D.P.stable.defined_of_mapsTo (D.Y.isClosed.preimage D.section_regular.continuous)
    intro σ t ht
    change D.sectionMap (D.P.stable.act σ t) ∈ (D.Y : Set D.B.X)
    rw [D.section_equivariant]
    exact D.stable.mapsTo_envelope _ σ ht
  exact D.P.D.M.arithmeticClosure_minimal hd (singleton_subset_iff.mpr
    (show D.sectionMap D.P.b ∈ (D.Y : Set D.B.X) from D.section_center.symm ▸ D.mem_Y z))

end ZilberPink.Coordinates.Spread.Data
