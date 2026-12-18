import ZilberPink.FiberPatch
import ZilberPink.GenericRootProduct
import ZilberPink.RootSelections

/-!
# Eliminating the vertical variable in one neighborhood

The fiber list uses distinct roots, so its product has no
contribution from the choice of multiplicities in preparation.
-/

namespace ZilberPink.Coordinates.Weierstrass

open ComplexGerms Filter Set RootElimination
open scoped Topology

variable {d : ℕ} {x : Vec d} {w : ℂ} {S : Set (Vec d × ℂ)}

namespace FiberPatch

variable {I : Type} [Finite I] {Q : Set I → Prop} (a : FiberPatch S x w I Q)

/-- Shift every chosen root back to its original coordinate. -/
noncomputable def roots (y : Vec d) : Finset ℂ :=
  (rootSet Q (monicPoly (a.c y)) (fun i => lowerPoly (a.r i y))).image (w + ·)

omit [Finite I] in
theorem mem_roots : ∀ᶠ y in 𝓝 x, ∀ z, z ∈ a.roots y ↔ (y, z) ∈ S ∧ z ∈ a.U := by
  filter_upwards [a.eq] with y hy z
  have hp := (monicPoly_degree (a.c y)).1.ne_zero
  unfold roots
  simp only [Finset.mem_image, mem_rootSet hp, eval_monicPoly, eval_lowerPoly]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (hy u).mpr hu
  · intro h
    refine ⟨z - w, (hy _).mp ?_, by simp⟩
    simpa using h

omit [Finite I] in
theorem card_roots (y : Vec d) : (a.roots y).card ≤ a.m := by
  classical
  unfold roots rootSet
  refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
  exact ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)).trans_eq
    (monicPoly_degree _).2

theorem generic_analytic :
    ∀ᶠ t in generic x, ∀ u : ℂ,
      AnalyticAt ℂ (fun v : Vec d × ℂ => ∏ z ∈ a.roots v.1, (v.2 - z)) (t, u) := by
  have h := generic_analytic_rootProduct
    (Eventually.of_forall (fun y => monicPoly_degree (a.c y)))
    (fun i => Eventually.of_forall (fun y => natDegree_lowerPoly_le (a.r i y)))
    (analytic_monicPoly_coeff a.analytic) (fun i => analytic_lowerPoly_coeff (a.tests i)) Q
  filter_upwards [h] with t ht u
  let f := fun v : Vec d × ℂ => (v.1, v.2 - w)
  have hf : AnalyticAt ℂ f (t, u) := analyticAt_fst.prod (analyticAt_snd.sub analyticAt_const)
  refine ((ht (u - w)).comp_of_eq hf rfl).congr (.of_forall fun v => ?_)
  simp only [Function.comp_apply, f, roots]
  rw [Finset.prod_image (fun _ _ _ _ he => add_left_cancel he)]
  simp only [sub_sub]

def projection (a : FiberPatch S x w I Q) : Set (Vec d) :=
  {y | ∃ z ∈ a.U, (y, z) ∈ S}

omit [Finite I] in
theorem projection_eq :
    ∀ᶠ y in 𝓝 x, (∃ z, (monicPoly (a.c y)).eval z = 0 ∧
      Q {i | (lowerPoly (a.r i y)).eval z = 0}) ↔ y ∈ a.projection := by
  filter_upwards [a.eq] with y hy
  simp only [eval_monicPoly, eval_lowerPoly, projection, mem_setOf_eq]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨_, ((hy z).mpr hz).symm⟩
  · rintro ⟨z, hz, h⟩
    exact ⟨z - w, (hy _).mp (by simpa using And.intro h hz)⟩

theorem constructible : ConstructibleAt a.projection x :=
  (constructible_exists_root (Eventually.of_forall (fun y => monicPoly_degree (a.c y)))
    (fun i => Eventually.of_forall (fun y => natDegree_lowerPoly_le (a.r i y)))
    (analytic_monicPoly_coeff a.analytic) (fun i => analytic_lowerPoly_coeff (a.tests i)) Q).congr
    a.projection_eq

theorem zeros (a : FiberPatch S x w I (fun D => ∀ i, i ∈ D)) : ZerosAt a.projection x :=
  (analytic_tests (Eventually.of_forall (fun y => monicPoly_degree (a.c y)))
    (fun i => Eventually.of_forall (fun y => natDegree_lowerPoly_le (a.r i y)))
    (analytic_monicPoly_coeff a.analytic) (fun i => analytic_lowerPoly_coeff (a.tests i))).congr
    a.projection_eq

end FiberPatch

theorem Vertical.constructible_patch (h : Vertical S x w)
    (hs : ConstructibleAt S (x, w)) {U : Set ℂ} (hu : U ∈ 𝓝 w) :
    ∃ (I : Type) (_ : Finite I) (Q : Set I → Prop) (a : FiberPatch S x w I Q), a.U ⊆ U := by
  obtain ⟨F, ha, D, _, hd⟩ := hs.exists_patterns
  let Q := fun (T : Set ↥F) => ∃ G ∈ D, ∀ f : ↥F, f ∈ T ↔ f.val ∈ G
  have he : ∀ᶠ u in 𝓝 (x, w), u ∈ S ↔ Q {i | i.val u = 0} := by
    filter_upwards [hd] with u h
    simpa only [Q, mem_setOf_eq, Subtype.forall] using h
  obtain ⟨a, ha⟩ := h.exists_patch (fun i : ↥F => i.val) (fun i => ha i i.property) he hu
  exact ⟨↥F, inferInstance, Q, a, ha⟩

theorem Vertical.zero_patch (h : Vertical S x w)
    (hs : ZerosAt S (x, w)) {U : Set ℂ} (hu : U ∈ 𝓝 w) :
    ∃ (I : Type) (_ : Finite I) (a : FiberPatch S x w I (fun D => ∀ i, i ∈ D)), a.U ⊆ U := by
  obtain ⟨F, ha, he⟩ := hs
  have h' : ∀ᶠ u in 𝓝 (x, w), u ∈ S ↔ ∀ i : ↥F, i.val u = 0 := by
    simpa only [Subtype.forall] using he
  obtain ⟨a, ha⟩ := h.exists_patch (Q := fun D => ∀ i, i ∈ D)
    (fun i : ↥F => i.val) (fun i => ha i i.property) h' hu
  exact ⟨↥F, inferInstance, a, ha⟩

end ZilberPink.Coordinates.Weierstrass
