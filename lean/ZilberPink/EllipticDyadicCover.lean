import ZilberPink.GaloisFunctionRational
import ZilberPink.ChartCover
import ZilberPink.EllipticDyadicCritical
import ZilberPink.LegendreLine
import ZilberPink.LegendreModularFiber

/-! The Legendre j-map is a finite covering after deleting the critical values and their fibers. -/

/-! Arithmetic morphisms of punctured planes are local homeomorphisms away from ramification. -/

namespace ZilberPink.EllipticDyadic

open PathCover Set Function Filter
open scoped Topology
noncomputable section

open RiemannCover Topology

variable {P Q : Finset ℂ} (F : PlaneFunction P Q) (hd : ∀ z ∉ P, deriv F.val z ≠ 0)

include hd in
theorem localHomeomorph : IsLocalHomeomorph F.map := by
  have ho : IsOpenMap F.map := by
    intro U hU
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x,hx,rfl⟩
    have h := (F.analytic x.property).hasStrictDerivAt
    let N := hd x.val x.property
    have hv := (F.analytic x.property).analyticAt_localInverse N
    have hm := hv.continuousAt.tendsto
    rw [(h.eventually_left_inverse N).self_of_nhds] at hm
    have hi : Subtype.val '' U ∈ 𝓝 x.val :=
      ((isOpen_punctured _).isOpenMap_subtype_val U hU).mem_nhds ⟨x,hx,rfl⟩
    have hh := (hm.eventually hi).and (h.eventually_right_inverse N)
    filter_upwards [continuous_subtype_val.continuousAt.eventually hh] with y hy
    obtain ⟨z,hz,he⟩ := hy.1
    exact ⟨z,hz,Subtype.ext ((congrArg F.val he).trans hy.2)⟩
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  have he := (F.analytic x.property).hasStrictDerivAt.eventually_left_inverse (hd _ x.property)
  obtain ⟨U,hU,hu,hx⟩ := mem_nhds_iff.mp (continuous_subtype_val.continuousAt (x:=x) |>.eventually he)
  refine ⟨U,hu.mem_nhds hx,isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨F.map.continuous.comp continuous_subtype_val,?_,ho.comp hu.isOpenMap_subtype_val⟩⟩
  intro y z h
  have hk : F.val y.val.val = F.val z.val.val := congrArg Subtype.val h
  have ha := hU y.property
  have hb := hU z.property
  exact Subtype.ext (Subtype.ext (ha.symm.trans ((congrArg _ hk).trans hb)))

end
end ZilberPink.EllipticDyadic

/-! Deleting finitely many algebraic sites makes a nonconstant rational coordinate unramified. -/

namespace ZilberPink.EllipticDyadic

open PathCover Set Function Filter
open scoped Topology
noncomputable section

open RiemannCover
namespace Chart

variable {P : Finset ℂ} (C : Chart P) (R : Finset ℂ)

def branch := C.finite_bad.toFinset.image C.J.val

theorem algebraic_branch (u : ℂ) (hu : u ∈ C.branch) : IsAlgebraic ℚ u := by
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hu
  exact C.arithmetic_value (C.algebraic_bad (C.finite_bad.mem_toFinset.mp hz))

def cut := P ∪ C.finite_bad.toFinset ∪ R.biUnion (fun u => (C.finite_level u).toFinset)

theorem mem_cut (z : ℂ) : z ∉ C.cut R ↔ z ∉ P ∧ deriv C.J.val z ≠ 0 ∧ C.J.val z ∉ R := by
  simp only [cut,Finset.mem_union,Finset.mem_biUnion,Set.Finite.mem_toFinset,not_or,bad,level,mem_setOf_eq]
  constructor
  · rintro ⟨⟨h,h'⟩,hh⟩
    exact ⟨h,fun e => h' ⟨h,e⟩,fun u => hh ⟨_,u,h,rfl⟩⟩
  rintro ⟨h,h',hh⟩
  exact ⟨⟨h,fun e => h' e.2⟩,fun ⟨u,hu,_,he⟩ => hh (he.symm ▸ hu)⟩

theorem mem_branch_cut (z : ℂ) : z ∉ C.cut C.branch ↔ z ∉ P ∧ C.J.val z ∉ C.branch := by
  rw [mem_cut]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun ⟨hz,he⟩ => ⟨hz,fun e => he
    (Finset.mem_image.mpr ⟨z,C.finite_bad.mem_toFinset.mpr ⟨hz,e⟩,rfl⟩),he⟩⟩

theorem subset_cut : P ⊆ C.cut R := fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ h)

theorem algebraic_cut (hR : ∀ t ∈ R, IsAlgebraic ℚ t) (z : ℂ) (hz : z ∈ C.cut R) : IsAlgebraic ℚ z := by
  simp only [cut,Finset.mem_union,Finset.mem_biUnion,Set.Finite.mem_toFinset] at hz
  rcases hz with (h|h)|⟨u,hu,h⟩
  · exact C.sites z h
  · exact C.algebraic_bad h
  exact C.algebraic_level (hR u hu) h

def small : PlaneFunction (C.cut R) R :=
  ⟨C.J.a,C.J.b,fun t ht => C.J.nonzero t ((C.mem_cut R t).mp ht).1,
    fun t ht => ((C.mem_cut R t).mp ht).2.2⟩

theorem algebraic_small : (C.small R).Algebraic := C.algebraic

theorem deriv_small (t : ℂ) (ht : t ∉ C.cut R) : deriv (C.small R).val t ≠ 0 :=
  ((C.mem_cut R t).mp ht).2.1

theorem finite_small (u : punctured R) : ((C.small R).map ⁻¹' {u}).Finite := by
  apply Set.Finite.of_finite_image _ Subtype.val_injective.injOn
  refine (C.finite_level u.val).subset ?_
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨((C.mem_cut R t.val).mp t.property).1,congrArg Subtype.val ht⟩

end Chart

end
end ZilberPink.EllipticDyadic

/-! ## The covering over the regular values -/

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
