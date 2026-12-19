import ZilberPink.BranchSource
import ZilberPink.CuspEquationsBoundary

/-!
# Choosing parameters at nearby points of a crossing chart

Only a right inverse is required for the chart. The order
test at a parameter supplied by that inverse detects all
plots on the base.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CuspChart

open Set Filter JointCusp DomainQuotient Function
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r p e : ℕ} {M : ProjectiveModel X n}
    {U : Set X} {ho : IsOpen U} {x : X} (A : M.CuspChart U x)

theorem exists_parameters (L : M.LocalPlot univ x e) :
    ∃ q : X → Vec A.k × Vec A.d, M.GermAnalytic q x ∧ q x = 0 ∧ M.Near x (fun y => A.g (q y) = y) := by
  obtain ⟨f,hf,h₀,he⟩ := A.recover L.plot L.center
  let u := L.q ∘ M.chart L.j
  have hu : M.GermAnalytic u x := L.germAnalytic_parameters
  have hu₀ : u x = 0 := L.origin
  rw [← hu₀] at hf he
  have hh := hu.continuousAt.eventually he
  refine ⟨f ∘ u,hu.comp hf,(congrArg f hu₀).trans h₀,?_⟩
  exact (((M.eventually_point_iff x _).mp hh).and L.recovers).mono fun y hy => hy.1.trans (hy.2 (mem_univ y)).2

variable [IrreducibleSpace U]

theorem open_source {z : Vec A.k × Vec A.d} (hz : ‖z‖ < 1) (hd : divisor z ≠ 0) :
    (M.restrictOpen ho).AnalyticSource (openValue U ∘ A.g) z := by
  obtain ⟨hg,hu⟩ := A.source z hz
  intro d f hf he
  exact (hg f hf he).openValue (by simpa only [comp_apply,he] using hu.mpr hd)

variable {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} {D : Set (polarizedFrames w a Q)}
    (P : BranchMap (M.restrictOpen ho) Γ D p)

theorem order_at_parameter {q : X → Vec A.k × Vec A.d} {y : X} (hy : y ∈ U)
    (hq : M.GermAnalytic q y) (he : M.Near y (fun t => A.g (q t) = t)) (hz : ‖q y‖ < 1) (j : ℕ) :
    P.SourceOrder j (openValue U ∘ A.g) (q y) ↔ P.OrderAtLeast j (openValue U y) := by
  have h₀ := he.self
  have hd := (A.source _ hz).2.mp (h₀.symm ▸ hy)
  have hh : (openValue U ∘ A.g) (q y) = openValue U y := congrArg (openValue U) h₀
  rw [← hh]
  refine ⟨fun h => P.order_of_sourceOrder h ?_,fun h => P.sourceOrder_of (A.open_source hz hd) h⟩
  intro e g hc hg
  have hf := (M.sameCoordinates_restrictOpen ho).regular.preservesPlots hg
  have ht : (Subtype.val ∘ g) 0 = y := (congrArg Subtype.val (hc.trans hh)).trans (val_openValue hy)
  refine ⟨q ∘ Subtype.val ∘ g,(ht.symm ▸ hq).plot hf,congrArg q ht,?_⟩
  filter_upwards [hf.eventually_of_near (ht.symm ▸ he)] with t ht
  exact (congrArg (openValue U) ht).trans (openValue_eq (g t))

end
end ZilberPink.Coordinates.ProjectiveModel.CuspChart
