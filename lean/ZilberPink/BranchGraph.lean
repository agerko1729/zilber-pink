import ZilberPink.BranchMap
import ZilberPink.ProjectiveConnected

/-! # Propagating a local graph along a stratum of constant Jacobian order -/

namespace ZilberPink.Coordinates.DomainQuotient

open ComplexGerms.LocalBranch Set Filter Function
open scoped Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n d r k l p e : ℕ}
    {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} {D : Set (polarizedFrames w a Q)}
    {M : ProjectiveModel X n} {N : ProjectiveModel Y d}
    {u v : DomainQuotient Γ D} {x : X} {y : Y}

namespace BranchMap

variable [IrreducibleSpace X] (P : BranchMap M Γ D p) {m : ℕ}

def Order (m : ℕ) (x : X) := P.OrderAtLeast m x ∧ ¬ P.OrderAtLeast (m+1) x

def GenericOrders : Prop := ∀ Z : Subvariety X, ∃ (m : ℕ) (E : Set X), IsClosed E ∧
  ¬ (Z : Set X) ⊆ E ∧ ∀ x ∈ (Z : Set X) \ E, P.Order m x

omit [IrreducibleSpace X] in
theorem near_hasGraph_iff (A : M.LocalPlot univ x e) (hx : P.Order m x) :
    M.Near x (fun y => P.OrderAtLeast m y → (P.HasGraph y ↔ P.HasGraph x)) := by
  obtain ⟨_,⟨L⟩⟩ := P.charts (P.val x)
  have hf := P.germ L L.mem
  have hh := P.near (L.isOpen.mem_nhds L.mem)
  by_cases h : P.HasGraph x
  · exact (hh.and ((h L L.mem).near hf)).mono fun _ h' _ => iff_of_true ((P.graph_iff L h'.1).mpr h'.2) h
  have he : M.Near x (fun y => ¬ (M.ThickAt p m (P.coord L) y ∧ M.GraphAt p (P.coord L) y)) := by
    by_contra he
    exact h ((P.graph_iff L L.mem).mpr (ProjectiveModel.graphAt_of_limit A hf (hx.1 L L.mem)
      (mt (P.order_iff L L.mem _).mpr hx.2) he))
  exact (hh.and he).mono fun y hy ht => iff_of_false (fun h' => hy.2 ⟨ht L hy.1,h' L hy.1⟩) h

theorem graph_on_diff (hs : M.Smooth) {Z : Subvariety X} {E : Set X} (hE : IsClosed E)
    (ho : ∀ x ∈ (Z : Set X) \ E, P.Order m x) (hx : x ∈ (Z : Set X) \ E) (hg : P.HasGraph x) :
    ∀ y ∈ (Z : Set X) \ E, P.HasGraph y := by
  let U := M.value ⁻¹' ((Z : Set X) \ E)
  haveI : PreconnectedSpace U := Subtype.preconnectedSpace (M.isPreconnected_diff hE)
  have hh : IsLocallyConstant (fun t : U => P.HasGraph (M.value t)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    obtain ⟨A⟩ := hs.2.exists_local_plot (M.value t)
    have he : ∀ᶠ v in 𝓝 t.val, P.OrderAtLeast m (M.value v) → (P.HasGraph (M.value v) ↔ P.HasGraph (M.value t)) :=
      (M.eventually_point_iff _ _).mpr (P.near_hasGraph_iff A (ho _ t.property))
    filter_upwards [(continuous_subtype_val.tendsto t).eventually he] with v hv
    exact propext (hv (ho _ v.property).1)
  exact fun y hy => (hh.apply_eq_of_preconnectedSpace ⟨M.point y,hy⟩ ⟨M.point x,hx⟩).mpr hg

theorem analytic_order (hs : M.Smooth) (m : ℕ) {g : Vec e → X} (hg : M.Plot g) :
    ComplexGerms.ZerosAt {t | P.OrderAtLeast m (g t)} 0 := by
  obtain ⟨_,⟨L⟩⟩ := P.charts (P.val (g 0))
  obtain ⟨A⟩ := hs.2.exists_local_plot (g 0)
  apply (ProjectiveModel.analytic_thickAt (k := p) (m := m) A (P.germ L L.mem) hg rfl).congr
  exact (hg.eventually_of_near (P.near (L.isOpen.mem_nhds L.mem))).mono fun _ ht => (P.order_iff L ht m).symm

end BranchMap
end ZilberPink.Coordinates.DomainQuotient
