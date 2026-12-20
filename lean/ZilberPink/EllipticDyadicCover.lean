import ZilberPink.EllipticDyadicLocal
import ZilberPink.EllipticDyadicCut
import ZilberPink.LegendreLine
import ZilberPink.LegendreModularFiber

/-! The Legendre j-map is a finite covering after deleting the critical values and their fibers. -/

namespace ZilberPink.EllipticDyadic

open PathCover Set Function Filter
open scoped Topology
noncomputable section

open RiemannCover Legendre Topology
variable (C : Chart twice) (he : ∀ t ∉ twice, C.J.val t = jInvariant t)

private structure Transform where
  f : ℂ → ℂ
  off : ∀ z ∉ twice, f z ∉ twice
  invariant : ∀ z ∉ twice, jInvariant (f z) = jInvariant z
  continuous : ∀ z ∉ twice, ContinuousAt f z

private def Transform.comp (a b : Transform) : Transform :=
  ⟨a.f ∘ b.f,fun z hz => a.off _ (b.off z hz),
    fun z hz => (a.invariant _ (b.off z hz)).trans (b.invariant z hz),
    fun z hz => (a.continuous _ (b.off z hz)).comp (b.continuous z hz)⟩

private def invS : Transform where
  f := S
  off z hz := by
    have h : z ≠ 0 ∧ z ≠ 1 := by simpa [twice] using hz
    simp [twice,S,sub_eq_zero,h.1,h.2.symm]
  invariant z _ := jInvariant_S z
  continuous _ _ := continuousAt_const.sub continuousAt_id

private def invT : Transform where
  f := T
  off z hz := by
    have h : z ≠ 0 ∧ z ≠ 1 := by simpa [twice] using hz
    have h₀ : T z ≠ 0 := div_ne_zero h.1 (sub_ne_zero.mpr h.2)
    simp [twice,h₀,Delta.T_ne_one h.2]
  invariant z hz := by
    have h : z ≠ 0 ∧ z ≠ 1 := by simpa [twice] using hz
    exact jInvariant_T h.1 h.2
  continuous z hz := by
    have h : z ≠ 0 ∧ z ≠ 1 := by simpa [twice] using hz
    exact continuousAt_id.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr h.2)

private def moves : Fin 6 → Transform :=
  ![⟨id,fun _ h => h,fun _ _ => rfl,fun _ _ => continuousAt_id⟩,
    invS,invT,invS.comp invT,invT.comp invS,invS.comp (invT.comp invS)]

private theorem exists_move {x y : ℂ} (hx : x ∉ twice) (hy : y ∉ twice)
    (h : jInvariant y = jInvariant x) : ∃ i, y = (moves i).f x := by
  simp only [twice,Finset.mem_insert,Finset.mem_singleton,not_or] at hx hy
  rcases jInvariant_fiber hx.1 hx.2 hy.1 hy.2 h with h|h|h|h|h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩
  · exact ⟨4,h⟩
  exact ⟨5,h⟩

include he in
theorem covering : IsCoveringMap (C.small C.branch).map := by
  let G := (C.small C.branch).map
  let X := punctured (C.cut C.branch)
  have hi (t : X) := (C.mem_branch_cut t.val).mp t.property
  have hv (t : X) : (G t).val = jInvariant t.val := he _ (hi t).1
  have hs : Surjective G := by
    intro z
    obtain ⟨x,hx,hx',h⟩ := exists_jInvariant z.val
    have ho : x ∉ twice := by simp [twice,hx,hx']
    have hh : C.J.val x = z.val := (he _ ho).trans h
    exact ⟨⟨x,(C.mem_branch_cut x).mpr ⟨ho,hh.symm ▸ z.property⟩⟩,Subtype.ext hh⟩
  let v (i : Fin 6) (x : X) : X := ⟨(moves i).f x.val,by
    have h := (moves i).off _ (hi x).1
    apply (C.mem_branch_cut _).mpr
    refine ⟨h,?_⟩
    rw [he _ h,(moves i).invariant _ (hi x).1,←he _ (hi x).1]
    exact (hi x).2⟩
  have hc (i : Fin 6) : Continuous (v i) := (continuous_iff_continuousAt.mpr fun (x : X) =>
    ((moves i).continuous _ (hi x).1).comp continuous_subtype_val.continuousAt).subtype_mk _
  have hm (i : Fin 6) (x : X) : G (v i x) = G x := Subtype.ext
    ((hv _).trans (((moves i).invariant _ (hi x).1).trans (hv _).symm))
  have hl : IsLocalHomeomorph G := localHomeomorph _ (C.deriv_small C.branch)
  have hcl : IsClosedMap G := by
    intro A hA
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨x,rfl⟩ := hs z
    have hh : ∀ᶠ t in 𝓝 x, ∀ i, v i t ∉ A := eventually_all.mpr fun i =>
      (hc i).continuousAt.eventually (hA.isOpen_compl.eventually_mem (fun e => hz ⟨_,e,hm i x⟩))
    refine mem_of_superset (hl.isOpenMap.image_mem_nhds hh) ?_
    rintro _ ⟨t,ht,rfl⟩ ⟨w,hw,he⟩
    obtain ⟨i,h⟩ := exists_move (hi t).1 (hi w).1 ((hv w).symm.trans ((congrArg Subtype.val he).trans (hv t)))
    exact ht i ((show w = v i t from Subtype.ext h) ▸ hw)
  intro z
  refine hcl.isEvenlyCovered_of_openPartialHomeomorph (C.finite_small C.branch z) fun t _ => ?_
  obtain ⟨e,hx,h⟩ := hl t
  exact ⟨e,hx,h.symm⟩

end
end ZilberPink.EllipticDyadic
