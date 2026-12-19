import ZilberPink.ZNMap
import ZilberPink.YPUniversal

/-!
# Identifying the path covers above a covering map

A covering induces a homeomorphism on based path
classes. Its inverse lifts paths and preserves the
action of the source fundamental group.
-/

namespace ZilberPink.PathCover

open Function Set Filter Path.Homotopic.Quotient
open scoped Topology
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)) (hc : IsCoveringMap f) (x : X)

include hc in
theorem injective_imagePath : Injective (imagePath f (w := x)) := by
  let g := fun p : Total (f x) => (hc.monodromy p.path ⟨x,rfl⟩).val
  have hg (p : Total x) : g (imagePath f p) = p.proj :=
    congrArg Subtype.val (hc.monodromy_map p.path)
  rintro ⟨a,v⟩ ⟨b,w⟩ he
  have ht := congrArg g he
  rw [hg,hg] at ht
  change a = b at ht
  subst b
  apply congrArg (Total.mk a)
  apply hc.injective_path_homotopic_map
  change Total.mk (f a) (v.map f) = Total.mk (f a) (w.map f) at he
  simpa only [Total.mk.injEq,true_and,heq_eq_eq] using he

include hc in
theorem surjective_imagePath : Surjective (imagePath f (w := x)) := by
  rintro ⟨y,v⟩
  obtain ⟨γ,rfl⟩ := mk_surjective v
  let L := hc.liftPath γ.toContinuousMap x γ.source
  let δ : Path x (L 1) := ⟨L,hc.liftPath_zero ..,rfl⟩
  have hL : f ∘ L = γ := hc.liftPath_lifts γ.toContinuousMap x γ.source
  refine ⟨⟨_,mk δ⟩,?_⟩
  have h (a : X) (v : Path x a) (h : f ∘ v = γ) :
      imagePath f (Total.mk a (mk v)) = Total.mk y (mk γ) := by
    have he : f a = y := by simpa only [comp_apply,Path.target] using congrFun h 1
    subst y
    exact congrArg (fun p : Path (f x) (f a) => Total.mk (f a) (mk p)) (Path.ext h)
  exact h _ δ hL

include hc in
theorem open_imagePath (hX : HasBasis X) (hY : HasBasis Y) : IsOpenMap (imagePath f (w := x)) := by
  let i := imagePath f (w := x)
  have ho : IsOpenMap (Total.proj ∘ i) := hc.isOpenMap.comp (isCoveringMap hX x).isOpenMap
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨V,hV,hi⟩ := isLocallyInjective_iff_nhds.mp
    (isCoveringMap hY (f x)).isLocalHomeomorph.isLocallyInjective (i a)
  let W := U ∩ i ⁻¹' interior V
  have hW : IsOpen W := hU.inter (isOpen_interior.preimage (continuous_imagePath f))
  have hm : a ∈ W := ⟨ha,mem_interior_iff_mem_nhds.mpr hV⟩
  have hp : (Total.proj ∘ i) '' W ∈ 𝓝 (i a).proj := (ho W hW).mem_nhds (mem_image_of_mem _ hm)
  filter_upwards [hV,continuous_proj.continuousAt hp] with b hb he
  obtain ⟨u,hu,he⟩ := he
  exact ⟨u,hu.1,hi (interior_subset hu.2) hb he⟩

def homeoPath (hX : HasBasis X) (hY : HasBasis Y) : Total x ≃ₜ Total (f x) :=
  (Equiv.ofBijective _ ⟨injective_imagePath f hc x,surjective_imagePath f hc x⟩).toHomeomorphOfContinuousOpen
    (continuous_imagePath f) (open_imagePath f hc x hX hY)

end
end ZilberPink.PathCover
