import ZilberPink.ExtensionGeometryPatch

/-!
# Flat markings around points omitted from the open base
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {U : Set X} [Nonempty U] {ho : IsOpen U} {V : Variation (M.restrictOpen ho) r}

theorem TrivialLocalMonodromy.exists_mark (h : V.TrivialLocalMonodromy) (hs : M.Smooth)
    {x : X} (hx : x ∉ U) : ∃ P : V.PunctureMark, x ∈ P.W := by
  classical
  obtain ⟨W,hW,htr⟩ := h x hx
  obtain ⟨D,hD,hx,hDW,hpaths⟩ := exists_join_puncture (ho := ho) hs hW
  obtain ⟨y,hy,hy'⟩ := M.exists_in_open_near ho (nonempty_coe_sort.mp inferInstance)
    ((M.isOpen_points_iff _).mp hD _ hx)
  let b : U := ⟨y,hy⟩
  let N := M.restrictOpen ho
  let A := {z : N.Points | (N.value z).val ∈ W}
  have ht (u : U) (hu : u.val ∈ D) : JoinedIn A (N.point u) (N.point b) := hpaths u b hu hy'
  let L := fun u : U => if h : u.val ∈ D then V.transportChange (ht u h).somePath else 1
  have he (u : U) (hu : u.val ∈ D) : L u = V.transportChange (ht u hu).somePath := dif_pos hu
  let H := fun u => (L u).l * V.H u u
  refine ⟨⟨D,hD,V.Q b,H,L,?_,?_,?_,fun u _ p => (columnSpace_mul ..).symm,?_⟩,hx⟩
  · intro u hu
    rw [he u hu]
    exact V.transportChange_integral _
  · intro u hu
    rw [he u hu]
    exact V.transportChange_isometry _
  · intro u hu
    unfold H
    rw [he u hu]
    exact V.polarized_transportedFrame _
  intro u v γ hγ
  have hu : u.val ∈ D := by simpa using hγ 0
  have hv : v.val ∈ D := by simpa using hγ 1
  let p := (ht u hu).somePath
  let q := (ht v hv).somePath
  rw [he u hu,he v hv]
  have hh : range ((γ.trans q).trans p.symm) ⊆ A := by
    rw [Path.trans_range,Path.trans_range,Path.symm_range]
    exact union_subset (union_subset (range_subset_iff.mpr fun t => hDW (hγ t))
      (range_subset_iff.mpr (ht v hv).somePath_mem)) (range_subset_iff.mpr (ht u hu).somePath_mem)
  have hg := htr u ((γ.trans q).trans p.symm) (fun t => hh (mem_range_self t))
  rw [V.transportChange_trans_mul,V.transportChange_symm,V.transportChange_trans_mul] at hg
  exact (inv_mul_eq_one.mp hg).symm

noncomputable def TrivialLocalMonodromy.mark (h : V.TrivialLocalMonodromy) (hs : M.Smooth) (x : X) :
    V.PunctureMark := by
  classical
  exact if hx : x ∈ U then V.oldMark ⟨x,hx⟩ else (h.exists_mark hs hx).choose

@[simp] theorem TrivialLocalMonodromy.mark_val (h : V.TrivialLocalMonodromy) (hs : M.Smooth) (x : U) :
    h.mark hs x.val = V.oldMark x := dif_pos x.property

theorem TrivialLocalMonodromy.covers (h : V.TrivialLocalMonodromy) (hs : M.Smooth) (x : X) : x ∈ (h.mark hs x).W := by
  by_cases hx : x ∈ U
  · let y : U := ⟨x,hx⟩
    change y.val ∈ (h.mark hs y.val).W
    rw [h.mark_val hs y,V.mem_oldMark]
    exact V.covers _
  rw [TrivialLocalMonodromy.mark,dif_neg hx]
  exact (h.exists_mark hs hx).choose_spec

end ZilberPink.Coordinates.Variation
