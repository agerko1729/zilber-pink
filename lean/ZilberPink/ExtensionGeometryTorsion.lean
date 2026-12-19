import ZilberPink.ExtensionGeometryVariation

/-!
# Finite order local monodromy

This condition concerns every local loop, including products.
It pulls back along any regular map that extends continuously
to the surrounding models. If the global monodromy image of
the pullback is torsion-free, the pullback variation extends.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter
open scoped Topology

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m r : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m}
    {U : Set X} {P : Set T} {ho : IsOpen U} {hp : IsOpen P}

def TorsionLocalMonodromy (V : Variation (M.restrictOpen ho) r) : Prop :=
  ∀ x ∉ U, ∃ W : Set X, M.Near x (· ∈ W) ∧
    ∀ y : U, ∀ γ : Path ((M.restrictOpen ho).point y) ((M.restrictOpen ho).point y),
      (∀ t, ((M.restrictOpen ho).value (γ t)).val ∈ W) → IsOfFinOrder (V.transportChange γ)

variable {V : Variation (M.restrictOpen ho) r}

theorem TrivialLocalMonodromy.torsion (h : V.TrivialLocalMonodromy) : V.TorsionLocalMonodromy := by
  intro x hx
  obtain ⟨W,hW,h⟩ := h x hx
  exact ⟨W,hW,fun y γ hγ => (h y γ hγ).symm ▸ IsOfFinOrder.one⟩

theorem TorsionLocalMonodromy.near (h : V.TorsionLocalMonodromy) (x : X) :
    ∃ W : Set X, M.Near x (· ∈ W) ∧
      ∀ y : U, ∀ γ : Path ((M.restrictOpen ho).point y) ((M.restrictOpen ho).point y),
        (∀ t, ((M.restrictOpen ho).value (γ t)).val ∈ W) → IsOfFinOrder (V.transportChange γ) := by
  by_cases hx : x ∈ U
  · let y : U := ⟨x,hx⟩
    let A := V.oldMark y
    have hx' : x ∈ A.W := (V.mem_oldMark y y).mpr (V.covers y)
    refine ⟨A.W,(M.isOpen_points_iff _).mp A.isOpen _ hx',fun z γ hγ => ?_⟩
    have he : V.transportChange γ = 1 := mul_left_cancel ((A.parallel z z γ hγ).trans (mul_one _).symm)
    rw [he]
    exact IsOfFinOrder.one
  exact h x hx

theorem TorsionLocalMonodromy.pullback (h : V.TorsionLocalMonodromy)
    {f : P → U} (hf : (N.restrictOpen hp).RegularInCharts (M.restrictOpen ho) f)
    (F : T → X) (hc : Continuous (M.point ∘ F ∘ N.value)) (he : ∀ u : P, F u.val = (f u).val) :
    (V.pullback hf).TorsionLocalMonodromy := by
  intro x _
  obtain ⟨W,hW,hh⟩ := h.near (F x)
  have hn : N.Near x (· ∈ F ⁻¹' W) := (N.eventually_point_iff x (fun u => F (N.value u) ∈ W)).mp
    (hc.continuousAt.eventually ((M.eventually_point_iff (F x) (fun u => M.value u ∈ W)).mpr hW))
  refine ⟨F ⁻¹' W,hn,fun y γ hγ => ?_⟩
  rw [V.pullback_transportChange hf γ]
  apply hh (f y) (hf.onPath γ)
  intro t
  change (f ((N.restrictOpen hp).value (γ t))).val ∈ W
  rw [← he]
  exact hγ t

theorem TorsionLocalMonodromy.trivial [IrreducibleSpace U] (h : V.TorsionLocalMonodromy)
    (y : U) (hfree : ∀ e ∈ V.monodromyGroup y, IsOfFinOrder e → e = 1) :
    V.TrivialLocalMonodromy := by
  let S := M.restrictOpen ho
  letI := S.pathConnected_points
  intro x hx
  obtain ⟨W,hW,ht⟩ := h x hx
  refine ⟨W,hW,fun z γ hγ => ?_⟩
  let δ := PathConnectedSpace.somePath (S.point z) (S.point y)
  let e := MulAut.conj (V.transportChange δ)
  have hm : e (V.transportChange γ) ∈ V.monodromyGroup y := by
    refine ⟨δ.symm.trans (γ.trans δ),?_⟩
    change _ = V.transportChange δ * V.transportChange γ * (V.transportChange δ)⁻¹
    rw [transportChange_trans_mul,transportChange_trans_mul,transportChange_symm]
  have hi : Function.Injective e.toMonoidHom := e.injective
  exact e.injective ((hfree _ hm (hi.isOfFinOrder_iff.mpr (ht z γ hγ))).trans (map_one e).symm)

end ZilberPink.Coordinates.Variation
