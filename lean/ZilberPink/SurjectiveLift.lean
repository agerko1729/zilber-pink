import ZilberPink.MultisectionIndex
import ZilberPink.SmoothPiece
import ZilberPink.AAISheets
import ZilberPink.EACover

/-!
# Lifting a regular map through a surjection over a dense open

A smooth piece of a component of the incidence relation
dominates the source. A multisection gives a finite
covering over a nonempty open of that source.
-/

namespace ZilberPink.Coordinates

open Set Function Topology TopologicalSpace ProjectiveModel
noncomputable section

variable {A B C : ModelObj} {f : B.X → A.X} {g : C.X → A.X}
  (hf : B.M.RegularInCharts A.M f) (hg : C.M.RegularInCharts A.M g)

include hf hg in
theorem ProjectiveModel.RegularInCharts.exists_dominant_lift_of_dense (hs : Dense (g ⁻¹' range f)) :
    ∃ (D : ModelObj) (u : D.X → B.X) (v : D.X → C.X),
      D.M.RegularInCharts B.M u ∧ D.M.RegularInCharts C.M v ∧ DenseRange v ∧ f ∘ u = g ∘ v := by
  let E := B.product C
  let a := B.M.regular_fst C.M
  let b := B.M.regular_snd C.M
  let Y := {x : E.X | f x.fst = g x.snd}
  have hc : IsClosed Y := (hf.comp a).isClosed_equalizer (hg.comp b)
  letI := E.M.noetherian
  obtain ⟨S,hS,hc',hi,he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hc
  letI := hS.to_subtype
  let Z : S → Subvariety E.X := fun U => ⟨U.val,hi _ U.property,hc' _ U.property⟩
  let L (U : S) : Set C.X := b.imageClosure (Z U)
  have hcov : g ⁻¹' range f ⊆ ⋃ U, L U := by
    rintro t ⟨x,hx⟩
    have h : Product.mk x t ∈ Y := hx
    rw [he] at h
    obtain ⟨U,hU,hu⟩ := h
    exact mem_iUnion.mpr ⟨⟨U,hU⟩,subset_closure ⟨⟨x,t⟩,hu,rfl⟩⟩
  have hcL : IsClosed (⋃ U, L U) := isClosed_iUnion_of_finite (fun U => (b.imageClosure (Z U)).isClosed)
  have hb (t : C.X) (_ : t ∈ (whole C.X : Set C.X)) : ∃ U, t ∈ (b.imageClosure (Z U) : Set C.X) :=
    mem_iUnion.mp (closure_minimal hcov hcL (hs t))
  obtain ⟨U,hU⟩ := Cover.one_member (whole C.X).isIrreducible _ (fun U => (b.imageClosure (Z U)).isClosed) hb
  obtain ⟨P⟩ := E.exists_smoothPiece (Z U)
  let v := Product.snd ∘ P.val
  have hv : (Z U : Set E.X) ⊆ Product.snd ⁻¹' closure (range v) := by
    rw [← P.closure_range]
    exact closure_minimal (by rintro _ ⟨t,rfl⟩; exact subset_closure (mem_range_self t))
      (isClosed_closure.preimage b.continuous)
  have hZ : (Z U : Set E.X) ⊆ Y := he.symm ▸ subset_sUnion_of_mem U.property
  refine ⟨P.B,Product.fst ∘ P.val,v,a.comp P.regular,b.comp P.regular,?_,?_⟩
  · exact fun y => closure_minimal (image_subset_iff.mpr hv) isClosed_closure (hU (mem_univ y))
  exact funext fun t => hZ (P.closure_range ▸ subset_closure (mem_range_self t))

include hf hg in
theorem ProjectiveModel.RegularInCharts.exists_dominant_lift (hs : Surjective f) :
    ∃ (D : ModelObj) (u : D.X → B.X) (v : D.X → C.X),
      D.M.RegularInCharts B.M u ∧ D.M.RegularInCharts C.M v ∧ DenseRange v ∧ f ∘ u = g ∘ v :=
  hf.exists_dominant_lift_of_dense hg (fun t => subset_closure (hs (g t)))

namespace Multisection

variable {hf} (R : Multisection hf)

def piece : SmoothPiece A (whole A.X) where
  B := R.O
  val := Subtype.val
  regular := R.incl
  embedding := IsEmbedding.subtypeVal
  U := R.U
  isOpen := R.isOpen
  range_val := by
    change range (Subtype.val : R.U → A.X) = R.U ∩ univ
    simp

theorem onto_finite : Surjective (cutMap R.image) ∧ ∀ t, ((cutMap R.image) ⁻¹' {t}).Finite := by
  letI := R.O.M.pathConnected_points
  let w := R.O.M.point R.w
  let c := fun t : R.O.M.Points => Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath w t)
  let k := fun t => Equiv.ofBijective (R.cover.monodromy (c t)) (R.cover.monodromy_bijective (c t))
  letI : Finite ↥(R.map.onPoints ⁻¹' {w}) := R.finite.to_subtype
  constructor
  · intro t
    let y := k (R.O.M.point t) ⟨R.C.M.point R.y,rfl⟩
    exact ⟨R.C.M.value y.val,y.property⟩
  intro t
  exact finite_coe_iff.mp (Finite.of_surjective (k (R.O.M.point t)) (k (R.O.M.point t)).surjective)

end Multisection

include hf hg in
theorem ProjectiveModel.RegularInCharts.exists_finite_open_lift (hs : Surjective f) :
    ∃ (P : SmoothPiece C (whole C.X)) (D : ModelObj) (u : D.X → B.X) (v : D.X → P.B.X)
      (_ : D.M.RegularInCharts B.M u) (hv : D.M.RegularInCharts P.B.M v),
      IsCoveringMap hv.onPoints ∧ Surjective v ∧ (∀ x, (v ⁻¹' {x}).Finite) ∧ f ∘ u = g ∘ P.val ∘ v := by
  obtain ⟨T,u,v,hu,hv,hd,he⟩ := hf.exists_dominant_lift hg hs
  obtain ⟨R⟩ := hv.exists_multisection hd
  exact ⟨R.piece,R.C,u ∘ R.g,Coordinates.cutMap R.image,hu.comp R.regular,R.map,R.cover,
    R.onto_finite.1,R.onto_finite.2,funext fun t => congrFun he (R.g t)⟩

end
end ZilberPink.Coordinates
