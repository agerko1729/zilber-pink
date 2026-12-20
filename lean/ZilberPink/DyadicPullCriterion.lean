import ZilberPink.DyadicPullPrimitive
import ZilberPink.InducedTraceAdjoint

/-! One arithmetic mark and the same finite lists per moving rank suffice for both arithmetic questions. -/

namespace ZilberPink.RiemannCover

open PathCover Set Function Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine Fuchsian Arithmetic
local notation "P" => Fricke.points
local notation "hp" => algebraic_zero_one

variable {x : Space P} (hx : IsAlgebraic ℚ (planePoint x).val)

theorem exists_threePoint_arithmetic_tests :
    ∃ L : ∀ n, Finset (Variation (model P) n),
      (∀ n W, W ∈ L n → PrimitiveResidual x W) ∧
      (ThreePointConnections ↔ ∀ n W, W ∈ L n → ArithmeticConnection W) ∧
      (ThreePointReturns hx ↔ ∀ n W, W ∈ L n → HodgeReturns hp hx W) := by
  obtain ⟨L,hr,ht⟩ := exists_primitive_residual_tests hx
  refine ⟨L,hr,⟨fun h n W hw => h ⟨n,W,(hr n W hw).1.1.2.1⟩,?_⟩,
    ⟨fun h n W hw => h ⟨n,W,(hr n W hw).1.1.2.1⟩,?_⟩⟩
  · intro h V
    exact (ht (V.V.monodromyDimension x)).1.mp (fun n _ => h n) V.r V.V le_rfl
  intro h V
  exact (ht (V.V.monodromyDimension x)).2.mp (fun n _ => h n) V.r V.V le_rfl

theorem threePoint_joint_iff :
    (ThreePointConnections ∧ ThreePointReturns hx) ↔
      ∀ (Q : Finset ℂ) (hq : ∀ z ∈ Q, IsAlgebraic ℚ z) (y : Space Q) (hy : IsAlgebraic ℚ (planePoint y).val)
        (r : ℕ) (V : Variation (model Q) r) (D : V.MonodromySplit (smooth Q) y),
        HasAdjoint hq hy D ∧ ∃ T, FilteredLine.Presents D D.moving.variation.label T ∧ FilteredLine.Defined Q T := by
  constructor
  · rintro ⟨h,k⟩ Q hq y hy r V D
    exact ⟨(hasAdjoint_iff_original_returns hq hy D).mpr (k.line hq hy V),(h.arithmetic hq V).presentation hq D⟩
  intro h
  have ht (W : WeightedVariation (model P) 0) : ArithmeticConnection W.V ∧ HodgeReturns hp hx W.V := by
    obtain ⟨D⟩ := W.V.exists_monodromySplit_smooth (smooth P) x
    obtain ⟨h₁,h₂⟩ := h P hp x hx W.r W.V D
    exact ⟨(FilteredLine.arithmetic_iff_original D hp).mp h₂,(hasAdjoint_iff_original_returns hp hx D).mp h₁⟩
  exact ⟨fun W => (ht W).1,fun W => (ht W).2⟩

variable {hx}

theorem ThreePointReturns.curve {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {Q : Finset ℂ} {G : M.CurveProjection Q} (h : ThreePointReturns hx)
    (hG : G.Arithmetic) {z : X} (hz : M.AlgebraicPoint z) {hs : M.Smooth}
    {V : Variation M r} (D : V.MonodromySplit hs z) : hG.HasAdjoint hz D := by
  obtain ⟨q,⟨C⟩⟩ := G.regular.exists_directImageCharts G.cover ((model Q).point (G.f z)) (G.finite (G.f z))
  exact (hG.hasAdjoint_iff_push_returns hz D C).mpr (h.line hG.punctures (hG.planePoint_algebraic hz) (C.push V))

end
end ZilberPink.RiemannCover
