import ZilberPink.YXSheet

/-!
# A continuous family of line segments can be lifted together
-/

namespace ZilberPink.Energy.Hermitian.FlatCover

open Set unitInterval

variable {F Ω V : Type*} [TopologicalSpace Ω] [TopologicalSpace V] (X : FlatCover F Ω)

theorem sweep {H : I × V → ℂ} (hc : Continuous H) (hm : ∀ a, H a ∈ X.base)
    {f : V → Ω} (hf : Continuous f) (he : ∀ v, H (0, v) = X.z (f v)) :
    ∃ g : V → Ω, Continuous g ∧ ∀ v, X.z (g v) = H (1, v) := by
  let h : C(I × V, X.base) := ⟨fun a => ⟨H a, hm a⟩, hc.subtype_mk _⟩
  let k : C(V, Ω) := ⟨f, hf⟩
  have h₀ : ∀ v, h (0, v) = X.proj (k v) := fun v => Subtype.ext (he v)
  let L := X.cover.liftHomotopy h k h₀
  refine ⟨fun v => L (1, v), L.continuous.comp (continuous_const.prodMk continuous_id), fun v => ?_⟩
  exact congrArg Subtype.val (congrFun (X.cover.liftHomotopy_lifts h k h₀) (1, v))

theorem sheet_of_section {S : Set ℂ} (ho : IsOpen S) {f : S → Ω} (hf : Continuous f)
    (he : ∀ v, X.z (f v) = v.val) {p : Ω} (hp : X.z p ∈ S) :
    ∃ B : Sheet X, B.region = S ∧ B.lift (X.z p) = p := by
  classical
  let g := fun z => if h : z ∈ S then f ⟨z, h⟩ else p
  have hg : ContinuousOn g S := by
    rw [continuousOn_iff_continuous_restrict]
    have h : S.restrict g = f := by funext v; exact dif_pos v.property
    rwa [h]
  let B : Sheet X := ⟨S, ho, g, hg, fun z hz => by rw [show g z = f ⟨z, hz⟩ from dif_pos hz, he]⟩
  obtain ⟨a, ha⟩ := B.exists_label hp
  exact ⟨B.shift a, rfl, ha.2⟩

end ZilberPink.Energy.Hermitian.FlatCover
