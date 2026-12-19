import ZilberPink.AdherenceChart
import ZilberPink.QCLeaf

/-!
# Separation on an analytic germ with an arithmetic leaf presentation
-/

namespace ZilberPink.ComplexGerms

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates

open MvPolynomial Separation Separation.Curve

variable {d : ℕ} (S T : Set (Vec d)) (x : Vec d)

/-- The point is generic for the polynomial relations of T over ℚ̄. -/
def GenericOverAlgebraics : Prop :=
  x ∈ T ∧ ∀ p : MvPolynomial (Fin d) ℂ, (∀ j, IsAlgebraic ℚ (p.coeff j)) →
    eval x p = 0 → ∀ y ∈ T, eval y p = 0

/-- A possibly different framed presentation whose image fills the germ.
Coordinates and tangent fields are rational along the leaf over ℚ̄. -/
structure ArithmeticLeaf where
  k : ℕ
  n : ℕ
  g : Vec k → Vec n
  F : Vec k → Vec d
  analytic : AnalyticAt ℂ g 0
  algebraic : ∀ i, IsAlgebraic ℚ (g 0 i)
  frame : TangentFrame g
  coords : ∀ i, RegularOverAlgebraics g (fun t => F t i)
  point : F 0 = x
  image : Filter.map F (𝓝 0) = 𝓝[S] x

variable {S T x} {U : Set (Vec d)} (L : AttachedChart S x U)

theorem AttachedChart.generic_leaf (h : GenericOverAlgebraics T x) (A : ArithmeticLeaf S (L.g 0)) :
    DenseChart T A.F := by
  intro p hp he
  apply h.2 p hp
  let B := {y : Vec d | MvPolynomial.eval y p = 0}
  have ha (y) : ZerosAt B y :=
    ZerosAt.zero (AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) p)
  apply L.attached B (fun y _ => ha y)
  have hm : B ∈ 𝓝[S] (L.g 0) := by rw [← A.image]; exact he
  exact (tendsto_nhdsWithin_iff.mpr
    ⟨L.analytic.continuousAt.tendsto,L.lands.mono fun _ hu => hu.1.1⟩).eventually hm

theorem AttachedChart.separated_leaf (h : GenericOverAlgebraics T x) (hs : S ∩ U ⊆ T)
    (ho : IsOpen U) (A : ArithmeticLeaf S (L.g 0)) :
    ∃ y ∈ S ∩ U, Separation.SeparatedOn T y := by
  have hu : ∀ᶠ t in 𝓝 0, A.F t ∈ S ∩ U := by
    change S ∩ U ∈ Filter.map A.F (𝓝 0)
    rw [A.image]
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds L.lands.self_of_nhds.1.2))
  obtain ⟨t,ht,he⟩ := A.frame.exists_separatedOn A.analytic A.algebraic A.coords
    (L.generic_leaf h A) (hu.mono fun _ hv => hs hv) hu
  exact ⟨A.F t,ht,he⟩
end
end ZilberPink.ComplexGerms
