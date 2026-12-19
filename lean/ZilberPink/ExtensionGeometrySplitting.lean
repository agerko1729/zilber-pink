import ZilberPink.ExtensionGeometryOverlap
import ZilberPink.LocalLattice

/-!
# Polarized splitting data in an extended marking
-/

namespace ZilberPink.Coordinates.Variation.PunctureMark

open HorizontalExtension Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {U : Set X} [Nonempty U] {ho : IsOpen U} {V : Variation (M.restrictOpen ho) r}

private noncomputable def into (U : Set X) [Nonempty U] (x : X) : U := by
  classical
  exact if h : x ∈ U then ⟨x,h⟩ else Classical.arbitrary _

omit [TopologicalSpace X] in
private theorem into_val (y : U) : into U y.val = y := dif_pos y.property

omit [TopologicalSpace X] in
private theorem val_into {x : X} (hx : x ∈ U) : (into U x).val = x :=
  congrArg Subtype.val (into_val ⟨x,hx⟩)

private theorem plot_into {d : ℕ} {g : Vec d → X} (hg : M.Plot g) (hx : g 0 ∈ U) :
    (M.restrictOpen ho).Plot (into U ∘ g) := by
  have h : ∀ᶠ t in 𝓝 0, (into U (g t)).val = g t := (hg.eventually_of_near (M.near_of_isOpen ho hx)).mono
    fun _ h => val_into h
  obtain ⟨j,hj,ha⟩ := hg
  refine ⟨j,(hj.and h).mono fun t ht => ?_,ha.congr (h.mono fun _ ht => congrArg (M.chart j) ht.symm)⟩
  change M.rep (into U (g t)).val j ≠ 0
  rw [ht.2]
  exact ht.1

variable [IrreducibleSpace X] (P : V.PunctureMark) (hs : M.Smooth)

include hs

theorem exists_splitting :
    ∃ G : X → Mat r, (∀ t : U, G t.val = P.H t) ∧ ∀ x ∈ P.W, PlotHodgeAt M V.weight V.label P.Q G x := by
  let H := P.H ∘ into U
  have hH (t : U) : H t.val = P.H t := congrArg P.H (into_val t)
  have hp (x : X) (hx : x ∈ P.W) (hu : x ∈ U) : PlotHodgeAt M V.weight V.label P.Q H x := by
    let t : U := ⟨x,hu⟩
    let L := V.oldMark t
    have ht : x ∈ L.W := (V.mem_oldMark t t).mpr (V.covers _)
    let e := P.overlap L hs x
    refine ⟨(hH t).symm ▸ P.polarized t hx,fun d f hf he => ?_⟩
    have hg := plot_into (ho := ho) hf (he.symm ▸ hu)
    have h₀ : (into U ∘ f) 0 = t := by rw [Function.comp_apply,he]; exact into_val t
    obtain ⟨F,hF⟩ := V.transversality t d _ hg (hg.eventually_of_near (h₀.symm ▸ V.openPatch t t (V.covers _)))
    refine ⟨_,hF.of_change e.l e.det_left_ne_zero ?_⟩
    have hh := (((P.near hx).and (L.near ht)).and (P.locallyConstant L hs hx ht)).and (M.near_of_isOpen ho hu)
    filter_upwards [hf.eventually_of_near (he.symm ▸ hh)] with y hy p
    let u := into U (f y)
    have heq : u.val = f y := val_into hy.2
    have ha : u.val ∈ P.W := heq.symm ▸ hy.1.1.1
    have hb : u.val ∈ L.W := heq.symm ▸ hy.1.1.2
    have he' : P.overlap L hs u.val = e := ((congrArg (P.overlap L hs) heq).trans hy.1.2).trans (congrArg _ he)
    exact e.step_image (L.polarized _ hb).basis (P.polarized _ ha).basis
      (he' ▸ P.overlap_piece L hs u ha hb) p
  obtain ⟨G,hG,h⟩ := exists_marked_extension hs ho (nonempty_coe_sort.mp inferInstance) P.isOpen hp
  exact ⟨G,fun t => (hG t.property).trans (hH t),h⟩

noncomputable def splitting : X → Mat r := (P.exists_splitting hs).choose

theorem splitting_val (t : U) : P.splitting hs t.val = P.H t := (P.exists_splitting hs).choose_spec.1 t

theorem hodge {x} (hx : x ∈ P.W) : PlotHodgeAt M V.weight V.label P.Q (P.splitting hs) x :=
  (P.exists_splitting hs).choose_spec.2 x hx

end ZilberPink.Coordinates.Variation.PunctureMark
