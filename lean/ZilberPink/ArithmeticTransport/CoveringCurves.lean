import ZilberPink.AALGraph
import ZilberPink.ArithmeticTransport.GaloisSections
import ZilberPink.RiemannArithmeticMarkedCurve

/-!
# Changing algebraic marks on an arithmetic covering curve

Lift the path section from the punctured line. A single reference
subgroup suffices. Fixing an additional chart tuple has relative index
bounded by its joint degree over the rationals.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection
open RiemannCover Trace Function
noncomputable section
variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
  {P : Finset ℂ} (G : M.CurveProjection P) {x y : X}

abbrev planePath (γ : Path (M.point x) (M.point y)) : Path (G.planePoint x) (G.planePoint y) :=
  γ.map G.planeMap.continuous

theorem travel_mark (γ : Path (M.point x) (M.point y)) :
    G.planeModel.travel (G.planePath γ) (G.planeMark x) = G.planeMark y :=
  G.planeCover.monodromy_map (Path.Homotopic.Quotient.mk γ)

def curveChange (γ : Path (M.point x) (M.point y)) : M.LoopCompletion x →* M.LoopCompletion y :=
  completedMap (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).toMonoidHom

theorem project_change (γ : Path (M.point x) (M.point y)) (u : M.LoopCompletion x) :
    G.planeCompletion y (curveChange γ u) =
      changeCompleted (G.planePath γ) (G.planeCompletion x u) := by
  refine completed_ext ((completedMap_continuous _).comp (completedMap_continuous _))
    ((completedMap_continuous _).comp (completedMap_continuous _)) ?_ u
  intro a
  change completedMap _ (completedMap _ (eta _ a)) = completedMap _ (completedMap _ (eta _ a))
  simp only [completedMap_eta]
  exact congrArg (eta _) (PathCover.map_change_point G.planeMap γ a)

def MarkedPair (x y : X) (H : Subgroup GalQ) : Prop :=
  ∀ g : H, ∃ σ : pathGroup (G.planePoint x) (G.planePoint y), Extends σ.val g.val ∧
    ∃ e : G.planeModel.Conjugate σ.val G.planeModel,
      e.map (M.point x) = M.point x ∧ e.map (M.point y) = M.point y

namespace MarkedPair
variable {G} {H : Subgroup GalQ} (A : G.MarkedPair x y H)
  (h : G.Arithmetic) (hx : M.AlgebraicPoint x) (hy : M.AlgebraicPoint y)

include A in
theorem source : H ≤ galoisGroup (G.planePoint x) := by
  intro g hg
  obtain ⟨σ, hs, _⟩ := A ⟨g, hg⟩
  exact ⟨pathGroup.source σ, hs⟩

include A in
theorem target : H ≤ galoisGroup (G.planePoint y) := by
  intro g hg
  obtain ⟨σ, hs, _⟩ := A ⟨g, hg⟩
  exact ⟨pathGroup.target σ, hs⟩

def atSource (g : H) : h.galoisGroup hx := by
  refine ⟨⟨g.val, A.source g.property⟩, ?_⟩
  obtain ⟨σ, hs, e, he, _⟩ := A g
  exact h.mem_galoisGroup_of_conjugate hx _ (pathGroup.source σ) hs e he

def atTarget (g : H) : h.galoisGroup hy := by
  refine ⟨⟨g.val, A.target g.property⟩, ?_⟩
  obtain ⟨σ, hs, e, _, he⟩ := A g
  exact h.mem_galoisGroup_of_conjugate hy _ (pathGroup.target σ) hs e he

variable (γ : Path (M.point x) (M.point y))

abbrev projected := pathSection h.punctures (h.planePoint_algebraic hx) (h.planePoint_algebraic hy)
  (G.planePath γ) H A.source A.target

theorem left_mem (g : H) : (A.projected h hx hy γ g).left ∈ (G.planeCompletion y).range := by
  obtain ⟨σ, hs, e, he, hf⟩ := A g
  rw [projected, pathSection_left _ _ _ _ _ _ _ g σ hs]
  apply Subgroup.inv_mem
  rw [G.mem_planeCompletion_range]
  have ht := pathGroup.travel (G.planePath γ) σ e (G.planeMark x)
  rw [show e.lift (pathGroup.source σ).property.1 (G.planeMark x) = G.planeMark x from Subtype.ext he,
    G.travel_mark, show e.lift (pathGroup.target σ).property.1 (G.planeMark y) = G.planeMark y from Subtype.ext hf] at ht
  exact ht

end MarkedPair
end
end ZilberPink.Coordinates.ProjectiveModel.CurveProjection

/-!
## The section on a marked covering curve embeds into that of the projected path
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection
open RiemannCover SemidirectProduct CurveAction Trace Function
noncomputable section
variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
  {P : Finset ℂ} {G : M.CurveProjection P} {x y : X}

namespace Arithmetic
variable (h : G.Arithmetic) (hy : M.AlgebraicPoint y)

def toLine : Total (h.galoisAction hy) →* Total (RiemannCover.galoisAction h.punctures (h.planePoint_algebraic hy)) :=
  MonoidHom.mk' (fun a => ⟨G.planeCompletion y a.left, a.right.val⟩) fun a b => by
    apply SemidirectProduct.ext
    · simp only [mul_left, map_mul, galoisAction_val]
    · rfl

theorem toLine_injective : Injective (h.toLine hy) := fun _ _ he =>
  SemidirectProduct.ext (G.planeCompletion_injective y (congrArg SemidirectProduct.left he))
    (Subtype.ext (congrArg SemidirectProduct.right he))

theorem toLine_inl (u : M.LoopCompletion y) : h.toLine hy (inl u) = inl (G.planeCompletion y u) := rfl

end Arithmetic

namespace MarkedPair
variable {H : Subgroup GalQ} (A : G.MarkedPair x y H)
  (h : G.Arithmetic) (hx : M.AlgebraicPoint x) (hy : M.AlgebraicPoint y)
  (γ : Path (M.point x) (M.point y))

def curveSection : H →* Total (h.galoisAction hy) := by
  let f (g : H) : Total (h.galoisAction hy) := ⟨(A.left_mem h hx hy γ g).choose, A.atTarget h hy g⟩
  have he (g : H) : h.toLine hy (f g) = A.projected h hx hy γ g :=
    SemidirectProduct.ext (A.left_mem h hx hy γ g).choose_spec rfl
  refine MonoidHom.mk' f fun a b => h.toLine_injective hy ?_
  rw [map_mul, he, he, he, map_mul]

theorem curveSection_right (g : H) : (A.curveSection h hx hy γ g).right = A.atTarget h hy g := rfl

theorem project_section (g : H) : h.toLine hy (A.curveSection h hx hy γ g) = A.projected h hx hy γ g :=
  SemidirectProduct.ext (A.left_mem h hx hy γ g).choose_spec rfl

theorem continuous_curveSection : Continuous (A.curveSection h hx hy γ) := by
  have hc : Continuous (A.projected h hx hy γ) := continuous_pathSection _ _ _ _ _ _ _
  have hl : Continuous (fun g => (A.curveSection h hx hy γ g).left) := by
    have he := (completedMap_continuous _).isClosedEmbedding (G.planeCompletion_injective y)
    apply he.isEmbedding.isInducing.continuous_iff.mpr
    exact ((continuous_left _).comp hc).congr fun g => (A.left_mem h hx hy γ g).choose_spec.symm
  have hr : Continuous (fun g => (A.curveSection h hx hy γ g).right) :=
    ((continuous_right _).comp hc).subtype_mk _
  exact continuous_induced_rng.mpr (hl.prodMk hr)

theorem curveSection_conj (g : H) (u : M.LoopCompletion x) :
    A.curveSection h hx hy γ g * inl (curveChange γ u) * (A.curveSection h hx hy γ g)⁻¹ =
      inl (curveChange γ (h.galoisAction hx (A.atSource h hx g) u)) := by
  apply h.toLine_injective hy
  simp only [map_mul, map_inv, project_section, Arithmetic.toLine_inl, project_change, Arithmetic.galoisAction_val]
  exact pathSection_conj _ _ _ _ _ _ _ g (G.planeCompletion x u)

theorem curveSection_path (δ : Path (M.point x) (M.point y)) (g : H) :
    let l := eta _ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.symm.trans δ)))
    A.curveSection h hx hy δ g = inl l * A.curveSection h hx hy γ g * (inl l)⁻¹ := by
  intro l
  have he : G.planeCompletion y l = eta _ (connectorLoop (G.planePath γ) (G.planePath δ)) := by
    rw [show G.planeCompletion y l = _ from completedMap_eta _ _]
    apply congrArg (eta _)
    change Path.Homotopic.Quotient.mk ((γ.symm.trans δ).map G.planeMap.continuous) =
      Path.Homotopic.Quotient.mk ((γ.map G.planeMap.continuous).symm.trans (δ.map G.planeMap.continuous))
    rw [Path.map_trans, Path.map_symm]
  apply h.toLine_injective hy
  simp only [map_mul, map_inv, project_section, Arithmetic.toLine_inl, he]
  exact pathSection_path _ _ _ _ _ _ _ _ g

end MarkedPair
end
end ZilberPink.Coordinates.ProjectiveModel.CurveProjection

/-!
## One reference group suffices on the whole curve. A new lift costs at most its chart degree
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic
open RiemannCover Set
noncomputable section
variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
  {P : Finset ℂ} {G : M.CurveProjection P} (h : G.Arithmetic) {x y : X}

def chartTuple (hx : M.AlgebraicPoint x) (i : Fin n) : Kbar :=
  ⟨M.chart G.j x i, mem_algebraicClosure_iff.mpr (h.stable.chart_algebraic hx (G.coord_ne x) i)⟩

abbrev chartField (hx : M.AlgebraicPoint x) := IntermediateField.adjoin ℚ (range (h.chartTuple hx))

local instance : IsAlgClosure ℚ Kbar := algebraicClosure.isAlgClosure ℚ ℂ

instance (hx : M.AlgebraicPoint x) : FiniteDimensional ℚ (h.chartField hx) :=
  IntermediateField.finiteDimensional_adjoin (fun a _ => Algebra.IsIntegral.isIntegral a)

theorem chart_index (hx : M.AlgebraicPoint x) (H : Subgroup GalQ) :
    (H ⊓ (h.chartField hx).fixingSubgroup).relIndex H ≤
      Module.finrank ℚ (IntermediateField.adjoin ℚ (range (M.chart G.j x))) := by
  haveI : IsGalois ℚ Kbar := ⟨⟩
  let E := h.chartField hx
  have hi : E.fixingSubgroup.index ≠ 0 := E.finrank_eq_fixingSubgroup_index ▸ Module.finrank_pos.ne'
  have he : E.map Kbar.val = IntermediateField.adjoin ℚ (range (M.chart G.j x)) := by
    erw [show E = IntermediateField.adjoin ℚ (range (h.chartTuple hx)) from rfl,
      IntermediateField.adjoin_map ℚ _ Kbar.val,← range_comp]
    rfl
  erw [Subgroup.inf_relIndex_left,← he,← (E.equivMap Kbar.val).toLinearEquiv.finrank_eq,
    E.finrank_eq_fixingSubgroup_index,← Subgroup.relIndex_top_right]
  exact Subgroup.relIndex_le_of_le_right le_top (by simpa using hi)

theorem exists_marked_group [IrreducibleSpace X] (hy : M.AlgebraicPoint y) (H : Subgroup GalQ)
    (ho : IsOpen (H : Set GalQ)) (hH : H ≤ RiemannCover.galoisGroup (G.planePoint y)) :
    ∃ L : Subgroup GalQ, L ≤ H ∧ IsOpen (L : Set GalQ) ∧
      ∀ x (hx : M.AlgebraicPoint x), G.MarkedPair x y (L ⊓ (h.chartField hx).fixingSubgroup) := by
  haveI : ConnectedSpace G.planeModel.Ω :=
    M.connectedSpace_points_iff.mpr ⟨⟨y⟩, M.classicallyConnected⟩
  obtain ⟨D, hD, hf⟩ := h.arithmetic_planeModel.finite_definition (h.planePoint_algebraic hy)
  let v (a : D) : Kbar := ⟨a.val, mem_algebraicClosure_iff.mpr (hD _ a.property)⟩
  let E := IntermediateField.adjoin ℚ (range v)
  haveI : FiniteDimensional ℚ E :=
    IntermediateField.finiteDimensional_adjoin (fun a _ => Algebra.IsIntegral.isIntegral a)
  refine ⟨H ⊓ E.fixingSubgroup, inf_le_left, ho.inter E.fixingSubgroup_isOpen, fun x hx g => ?_⟩
  let k : RiemannCover.galoisGroup (G.planePoint y) := ⟨g.val, hH g.property.1.1⟩
  let σ := extension k
  have fixed (F : IntermediateField ℚ Kbar) (hg : g.val ∈ F.fixingSubgroup) (a : Kbar) (ha : a ∈ F) :
      σ.val a.val = a.val :=
    (extends_extension k a).trans (congrArg Subtype.val ((F.mem_fixingSubgroup_iff g.val).mp hg a ha))
  obtain ⟨e, he⟩ := hf σ.val σ.property.2 fun a ha => fixed E g.property.1.2 (v ⟨a, ha⟩)
    (IntermediateField.subset_adjoin ℚ _ (mem_range_self _))
  have hx' : e.map (M.point x) = M.point x := by
    refine congrArg M.point (eq_of_chart_eq (G.coord_ne (M.value (e.map (M.point x)))) (G.coord_ne x) ?_)
    funext i
    exact (congrFun (e.pos (M.point x)) i.succ).trans (fixed _ g.property.2 (h.chartTuple hx i)
      (IntermediateField.subset_adjoin ℚ _ (mem_range_self _)))
  have hp := e.proj (M.point x)
  rw [hx'] at hp
  exact ⟨⟨σ.val,⟨hp.symm, σ.property.2⟩, σ.property⟩, extends_extension k, e, hx', he (G.planeMark y)⟩

end
end ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic
