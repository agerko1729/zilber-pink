import ZilberPink.AACSmooth

/-!
# Loops in an open subset of the classical space

Loops in an arbitrary classical open admit representatives
that stay in a given dense Zariski open, when based there.
-/

namespace ZilberPink.PathCover

open Set Topology Function Filter Path.Homotopic.Quotient
open scoped Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {U V : Set X}

theorem HasBasis.restrict_open (h : HasBasis X) (ho : IsOpen U) : HasBasis U := by
  intro T ht x hx
  obtain ⟨B,hB,hb,hy,hh⟩ := h _ (ho.isOpenMap_subtype_val T ht) x.val (mem_image_of_mem _ hx)
  let W : Set U := Subtype.val ⁻¹' B
  have he : Subtype.val '' W = B := by
    refine Subset.antisymm (image_preimage_subset ..) fun t ht => ?_
    obtain ⟨y,_,rfl⟩ := hB ht
    exact ⟨y,ht,rfl⟩
  refine ⟨W,?_,hb.preimage continuous_subtype_val,hy,IsEmbedding.subtypeVal.isSimplyConnected_image.mp ?_⟩
  · intro y hy
    obtain ⟨t,ht,he⟩ := hB hy
    exact Subtype.ext he ▸ ht
  rwa [he]

theorem LocalPaths.restrict_open (h : LocalPaths V) (ho : IsOpen U) :
    LocalPaths ((Subtype.val : U → X) ⁻¹' V) := by
  intro x T ht
  obtain ⟨W,hw,ho',hx⟩ := mem_nhds_iff.mp ht
  obtain ⟨B,hb,hj⟩ := h x.val _ ((ho.isOpenMap_subtype_val W ho').mem_nhds (mem_image_of_mem _ hx))
  refine ⟨Subtype.val ⁻¹' B,continuous_subtype_val.continuousAt hb,fun y hy z hz => ?_⟩
  obtain ⟨p,hp⟩ := hj y.val hy z.val hz
  have hmem (t : unitInterval) : p t ∈ U := by
    obtain ⟨w,_,he⟩ := (hp t).1
    exact he ▸ w.property
  let q : Path y z := ⟨⟨fun t => ⟨p t,hmem t⟩,p.continuous.subtype_mk _⟩,Subtype.ext p.source,Subtype.ext p.target⟩
  refine ⟨q,fun t => ⟨hw ?_,(hp t).2⟩⟩
  obtain ⟨w,h,he⟩ := (hp t).1
  exact (show w = q t from Subtype.ext he) ▸ h

theorem lift_loop_embedding {i : C(Y,X)} (hi : IsEmbedding i) (y : Y)
    (p : Path (i y) (i y)) (h : ∀ t, p t ∈ range i) :
    ∃ q : Path y y, q.map i.continuous = p := by
  choose q hq using h
  have he : i ∘ q = p := funext hq
  have hc : Continuous q := hi.isInducing.continuous_iff.mpr (he.symm ▸ p.continuous)
  exact ⟨⟨⟨q,hc⟩,hi.injective ((hq 0).trans p.source),hi.injective ((hq 1).trans p.target)⟩,Path.ext he⟩

theorem surjective_open_embedding (hb : HasBasis X) (hd : Dense V) (hp : LocalPaths V)
    (ho : IsOpen U) {i : C(Y,U)} (hi : IsEmbedding i)
    (hr : range i = (Subtype.val : U → X) ⁻¹' V) (y : Y) :
    Surjective (FundamentalGroup.map i y) := by
  let z : (Subtype.val : U → X) ⁻¹' V := ⟨i y,hr.subset (mem_range_self _)⟩
  have hs := dense_surjective (hb.restrict_open ho) (hd.preimage ho.isOpenMap_subtype_val)
    (hp.restrict_open ho) z
  intro t
  obtain ⟨a,ha⟩ := hs t
  obtain ⟨p,he⟩ := mk_surjective a.toPath
  have he' : FundamentalGroup.fromPath (mk p) = a := he
  rw [← he'] at ha
  obtain ⟨q,hq⟩ := lift_loop_embedding hi y (p.map continuous_subtype_val)
    (fun s => hr.symm.subset (p s).property)
  refine ⟨.fromPath (mk q),?_⟩
  change mk (q.map i.continuous) = t.toPath
  rw [hq]
  exact ha

end ZilberPink.PathCover
