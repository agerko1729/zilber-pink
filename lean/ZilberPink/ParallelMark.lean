import ZilberPink.ParallelLevel

/-!
# Arithmetic marks on parallel curves and their ambient monodromy
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CoverProjection

open Set Filter PrimeChart PathCover Function Topology
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {F : M.CoverProjection (d+1)} {A : ParallelSlices F.p} (D : F.ParallelField A)
open MvPolynomial PrimeChart.ArithmeticProjection Separation
open RiemannCover GaloisPacket LevelReturn Module
namespace ParallelField

def valueVector (t : A.offsets) (w : F.slice (A.line t)) : Vec (n+1) :=
  (F.curve (A.line t)).planeModel.F.pos ((F.model (A.line t)).point w)

structure MarkedParameter {m : ℕ} (P : Type) (S : P → Type) (v : (a : P) → S a → Vec m) (E : CoeffField) where
  a : P
  x : S a
  J : CoeffField
  [number : NumberField J]
  includeField : E ≤ J
  values : ∀ i, v a x i ∈ J

attribute [instance] MarkedParameter.number

abbrev Mark := MarkedParameter A.offsets (fun t => F.slice (A.line t)) (valueVector (F:=F) (A:=A)) D.E

namespace Mark
variable {D} (B : D.Mark)

abbrev L := A.line B.a
abbrev N := F.model B.L
abbrev G := F.curve B.L
def center := valueVector (F:=F) (A:=A) B.a B.x

theorem center_offset : F.offsetMap A B.center = B.a.val := ((F.range_slice A B.a _).mp (mem_range_self (B.N.point B.x))).2

theorem algebraic {v : ℂ} (hv : v ∈ B.J) : IsAlgebraic ℚ v :=
  (Algebra.IsAlgebraic.isAlgebraic (R:=ℚ) (⟨v,hv⟩ : B.J)).algHom B.J.val

theorem line_arithmetic : B.L.Arithmetic :=
  A.arithmetic_line B.a fun i => B.algebraic (by rw [← B.center_offset]; exact D.offset_mem B.includeField _ B.values _)

theorem point_arithmetic : B.N.AlgebraicPoint B.x :=
  B.N.algebraicPoint_of_chart (B.G.coord_ne _) fun i => B.algebraic (B.values i.succ)

variable {hM : M.StableOverAlgebraics} (hF : F.Arithmetic hM)

include hF in
theorem arithmetic : B.G.Arithmetic := hF.curve B.line_arithmetic

variable [IrreducibleSpace X] (hs : M.Smooth)

def surjectiveCurve : M.SurjectiveCurve := by
  haveI := F.irreducible_slice B.L
  let C : ModelObj := { X := F.slice B.L, n := n, M := B.N, smooth := B.G.smooth.smooth }
  let h := F.loops_slice B.L hs
  let T : M.SurjectiveCurve := ⟨C,B.L.P,B.G,Subtype.val,(F.coordinates _).regular,h.choose,h.choose_spec⟩
  exact T.rebase B.x

include hF in
theorem arithmetic_curve : (B.surjectiveCurve hs).Arithmetic hM :=
  ⟨B.arithmetic hF,(F.coordinates _).act_eq _ hM,B.point_arithmetic⟩

theorem embedded_curve : Topology.IsEmbedding (B.surjectiveCurve hs).f ∧ IsLocallyClosed (range (B.surjectiveCurve hs).f) ∧
    Topology.IsEmbedding (B.surjectiveCurve hs).regular.onPoints :=
  ⟨(F.coordinates _).isEmbedding,(F.coordinates _).isLocallyClosed_range,(F.coordinates _).isEmbedding_points⟩

end Mark
end ParallelField
end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection
