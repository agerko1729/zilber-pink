import ZilberPink.SpreadCharts
import ZilberPink.ArithmeticSpreadDimension
import ZilberPink.AAWParameter

/-!
# Smooth open models in arithmetic subvarieties

Restriction to a nonempty invariant open on which the
projection tests succeed gives a smooth irreducible model
stable over the algebraic numbers.
-/

namespace ZilberPink.Coordinates

open Set Filter ProjectiveModel Topology
open scoped Topology

namespace ProjectiveModel

variable {X : Type} [TopologicalSpace X] {n d : ℕ} (M : ProjectiveModel X n)

theorem goodCoordinates_of_open {U A : Set X} (ho : IsOpen U) {x : X} (hx : x ∈ U)
    (hg : x ∈ M.goodCoordinates (U ∩ A) d) : x ∈ M.goodCoordinates A d := by
  obtain ⟨j,q,hj,h⟩ := hg
  refine ⟨j,q,hj,fun he => h (mem_closure_iff_frequently.mpr ?_)⟩
  have hu : ∀ᶠ z : M.Product M in 𝓝 (Product.mk x x), z.fst ∈ U ∧ z.snd ∈ U :=
    ((ho.preimage (M.regular_fst M).continuous).inter
      (ho.preimage (M.regular_snd M).continuous)).mem_nhds ⟨hx,hx⟩
  exact ((mem_closure_iff_frequently.mp he).and_eventually hu).mono
    fun _ hz => ⟨⟨hz.2.1,hz.1.1⟩,⟨hz.2.2,hz.1.2.1⟩,hz.1.2.2⟩

end ProjectiveModel

namespace Spread

structure OpenModel (B : ModelObj) (hB : B.M.StableOverAlgebraics) (Y : Subvariety B.X) where
  U : Set B.X
  isOpen : IsOpen U
  nonempty : (U ∩ (Y : Set B.X)).Nonempty
  invariant : ∀ σ, MapsTo (hB.act σ) (U ∩ (Y : Set B.X)) (U ∩ (Y : Set B.X))
  good : U ∩ (Y : Set B.X) ⊆ B.M.goodCoordinates Y (Order.height Y).toNat

namespace OpenModel

variable {B : ModelObj} {hB : B.M.StableOverAlgebraics} {Y : Subvariety B.X} (L : OpenModel B hB Y)

theorem irreducible : IsIrreducible (L.U ∩ (Y : Set B.X)) := by
  refine ⟨L.nonempty,fun V W hV hW ⟨x,⟨hx,hx'⟩,hx''⟩ ⟨y,⟨hy,hy'⟩,hy''⟩ => ?_⟩
  obtain ⟨t,ht,⟨ht₁,ht₂⟩,_,ht₃⟩ := Y.isIrreducible.2 _ _ (L.isOpen.inter hV) (L.isOpen.inter hW)
    ⟨x,hx',hx,hx''⟩ ⟨y,hy',hy,hy''⟩
  exact ⟨t,⟨ht₁,ht⟩,ht₂,ht₃⟩

noncomputable def obj : ModelObj := by
  letI := Subtype.irreducibleSpace L.irreducible
  exact ⟨_,B.n,B.M.onOpenClosed L.isOpen Y.isClosed,(B.M.smooth_on_goodCoordinates L.isOpen L.good).smooth⟩

def val : L.obj.X → B.X := Subtype.val

theorem val_injective : Function.Injective L.val := Subtype.val_injective

theorem same : L.obj.M.SameCoordinates B.M L.val := B.M.sameCoordinates_onOpenClosed L.isOpen Y.isClosed

theorem regular : L.obj.M.RegularInCharts B.M L.val := L.same.regular

theorem stable : L.obj.M.StableOverAlgebraics := by
  intro σ x
  obtain ⟨c,hc,he⟩ := hB.act_spec σ (L.val x)
  exact ⟨⟨hB.act σ (L.val x),L.invariant σ x.property⟩,c,hc,he⟩

theorem act_val (σ : ArithmeticAut) (x : L.obj.X) :
    L.val (L.stable.act σ x) = hB.act σ (L.val x) := L.same.act_eq L.stable hB σ x

theorem regular_of_val {A : ModelObj} {f : A.X → L.obj.X}
    (hf : A.M.RegularInCharts B.M (L.val ∘ f)) : A.M.RegularInCharts L.obj.M f := hf

theorem dimension : sdim (whole L.obj.X) = sdim Y := by
  have h : L.obj.M.SmoothOfDim (Order.height Y).toNat := B.M.smooth_on_goodCoordinates L.isOpen L.good
  unfold sdim
  rw [h.eq_height]

theorem generic (x : L.obj.X) (hx : B.M.arithmeticClosure {L.val x} = (Y : Set B.X)) :
    L.obj.M.arithmeticClosure {x} = univ := by
  let Z := L.obj.M.arithmeticClosure {x}
  let W := closure (L.val '' Z)
  have hd : Chow.DefinedOverAlgebraics B.M.chow W := by
    apply hB.defined_of_mapsTo isClosed_closure
    intro σ
    apply MapsTo.closure _ (hB.act σ).continuous
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨L.stable.act σ t,(L.stable.image_arithmeticClosure {x} σ).subset (mem_image_of_mem _ ht),L.act_val σ t⟩
  have hw : (Y : Set B.X) ⊆ W := hx ▸ B.M.arithmeticClosure_minimal hd
    (singleton_subset_iff.mpr (subset_closure (mem_image_of_mem _ (L.obj.M.subset_arithmeticClosure _ rfl))))
  have he : L.val ⁻¹' W = Z := (L.same.isEmbedding.isInducing.closure_eq_preimage_closure_image Z).symm.trans
    (L.obj.M.arithmeticClosure_closed {x}).closure_eq
  exact eq_univ_of_forall fun t => he.subset (hw t.property.2)

end OpenModel
end Spread
end ZilberPink.Coordinates
