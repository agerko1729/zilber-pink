import ZilberPink.SPModelObj
import ZilberPink.GradingProjector
import ZilberPink.GradingLieDimension
import ZilberPink.CommensurableConjugate

/-!
# Denominators of rational projectors containing the point grading
-/

namespace ZilberPink.Coordinates.GradingProjector

open Function Set Filter
open scoped Topology
noncomputable section

open Module Matrix
variable {r : ℕ} {a : Fin r → ℤ} {B : Mat r} {Q : Matrix (Fin r) (Fin r) ℚ}

open EndHodge
variable {w : ℤ} {R : Submodule ℂ (Mat r)}

theorem exists_projector_lie (hB : Polarized w a Q B) (hr : RationalSpace R)
    (hc : GradingLie.Closed R) (ha : grade w a B ∈ R) :
    ∃ P : Projector (form Q) (subspace R),
      ∀ z ≠ 0, Commute P.val (torusOperator 0 (label a) (action B) z) := by
  apply exists_projector (EndHodge.polarized hB) (subspace R) (fun σ v hv => hr σ (unpack v) hv)
  intro z hz v hv
  rw [←action_torusOperator w a hB.basis hz]
  change unpack ((pair _ _).mulVec v) ∈ R
  rw [unpack_mulVec]
  have h := GradingLie.point_normalizes hB.basis hr hc ha
    (torus_le_pointGroup w a B (torusOperator_mem w a B hB.basis hz))
  exact h.2 _ hv

theorem Projector.clears {U : Submodule ℂ (Vec r)} (P : Projector Q U) :
    ∃ d : ℤ, d ≠ 0 ∧ FixedSpan.Integral ((d:ℂ) • P.val) := by
  have h (i j) : ∃ t : ℚ, (t:ℂ) = P.val i j :=
    rational_of_fixed (fun σ => congrFun (congrFun (P.rational σ) i) j)
  choose q hq using h
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun z : Fin r × Fin r => q z.1 z.2)
  refine ⟨d,nonZeroDivisors.ne_zero d.property,fun i j => ?_⟩
  obtain ⟨k,hk⟩ := hd (i,j)
  have he : (k:ℚ) = (d:ℤ)*q i j := by simpa [zsmul_eq_mul] using hk
  refine ⟨k,?_⟩
  change (k:ℂ) = ((d:ℤ):ℂ)*P.val i j
  rw [←hq]
  exact_mod_cast he

variable {M : ModelObj} (V : Variation M.M r) (x : M.X)

/-- A rational, bracket-closed space containing the circle grading
with a prescribed upper bound on its filtered rank. We bound only
the denominator of its orthogonal projection in the integral marking. -/
def Cert (N : ℕ) (s : ℤ) : Prop :=
  ∃ (R : Submodule ℂ (Mat r)) (P : Projector (form (V.Q x)) (subspace R)),
    RationalSpace R ∧ GradingLie.Closed R ∧ GradingLie.fiber V x ∈ R ∧
    Filtered.rank (parabolicSpace V.label (V.H x x)) R ≤ s ∧
    ∃ d : ℤ, d ≠ 0 ∧ d.natAbs ≤ N ∧ FixedSpan.Integral ((d:ℂ) • P.val)

theorem point_cert : ∃ N, Cert V x N (V.pointOrbitRank x) := by
  have hB := V.polarized x x (V.covers x)
  let G := rational_pointGroup V.weight V.label (V.H x x) hB.basis
  have ha := grade_mem_lie V.weight V.label (V.H x x) hB.basis
  have hr := GradingLie.rational_lie G
  have hc := GradingLie.closed_lie G
  obtain ⟨P,_⟩ := exists_projector_lie hB hr hc ha
  obtain ⟨d,hd,he⟩ := P.clears
  exact ⟨d.natAbs,lieSpace G,P,hr,hc,ha,le_rfl,d,hd,le_rfl,he⟩

end
end ZilberPink.Coordinates.GradingProjector
