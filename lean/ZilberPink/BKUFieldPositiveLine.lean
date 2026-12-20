import ZilberPink.BKUFieldLineSmall
import ZilberPink.BKUFieldPositive
import ZilberPink.BKUFieldPositiveMatch
import ZilberPink.BKUFieldSpecials
import ZilberPink.SpinFieldLowRank
import ZilberPink.UpperChartsArithmeticPoints

/-!
# Exact matching at transcendental parameters of moving binary systems

On the algebraically punctured line a transcendental parameter
generates the entire line as its arithmetic envelope. Arithmeticity
of the special loci in low rank then gives positive point orbit rank
for any binary variation of positive period dimension. Its Lie
projector is fixed by every comparison. In particular the local
matching and reality conditions both hold.
-/

namespace ZilberPink.Coordinates

open Filter Set
open scoped Topology
noncomputable section

namespace Variation.ArithmeticPatch

variable {B : ModelObj} {r s : ℕ} {V : Variation B.M r} {hb : B.M.StableOverAlgebraics}
    {x : B.X} {L : B.M.ImmersedPlot (whole B.X) x s}
    (D : V.ArithmeticPatch L) (P : ProjectiveModel.FieldProjection hb L)

theorem regular_projector_of_top (h : V.pointLieSpace x = ⊤) :
    CovariantRow.Regular P.C (D.projectorPatch.transported P (V.gradingVector x)) := by
  intro i
  obtain ⟨q, hq⟩ := V.gradingVector_rational x i
  have hv : IsAlgebraic ℚ (V.gradingVector x i) := hq ▸ isAlgebraic_algebraMap q
  apply (Fuchsian.regular_constant hv).congr
  exact (D.transported_projector_of_top P h).mono fun _ he => congrFun he.symm i

theorem projectorMatch_of_top (h : V.pointLieSpace x = ⊤) :
    D.projectorPatch.FirstOrderMatch P (V.gradingVector x) ∧
      D.projectorPatch.FirstOrderReal P (V.gradingVector x) := by
  have hr := D.regular_projector_of_top P h
  exact ⟨D.projectorPatch.firstOrderMatch_of_regular P hr,
    (D.projectorPatch.parallel_of_regular P hr).firstOrderReal (V.gradingVector_real x)⟩

end Variation.ArithmeticPatch

namespace AffineLine

variable {F : Finset ℂ} {x : Space F} (hp : ∀ t ∈ F, IsAlgebraic ℚ t)

theorem envelope_of_transcendental (h : (model F).StableOverAlgebraics)
    (hx : ¬ IsAlgebraic ℚ (coord x)) : h.envelope (ZilberPink.point x) = whole (Space F) := by
  by_contra hn
  obtain ⟨z, he⟩ := eq_point_of_lt_curve (smooth F).1 (sdim_whole F).le hn
  have ht := h.le_envelope (ZilberPink.point x) (mem_singleton x)
  rw [he] at ht
  change x = z at ht
  subst z
  exact hx ((singleton_defined_iff h x).mp ((h.envelope_eq_iff (ZilberPink.point x)).mp he))

variable {V : Variation (model F) 2} (hm : 0 < V.data.p (whole (Space F)))
    (hx : ¬ IsAlgebraic ℚ (coord x))

include hp hm hx in
theorem pointLieSpace_two_of_transcendental : V.pointLieSpace x = ⊤ := by
  let hb := stable_of_algebraic hp
  have h := Fuchsian.SpinSquare.PointField.specials_low_rank (V:=V) hp (by norm_num)
  have he := (Variation.arithmeticSpecials_iff_point_envelope (B:=ClosedFamily.plane F) hb).mp h x
  rw [envelope_of_transcendental hb hx] at he
  exact V.pointLieSpace_eq_top_two (he.symm ▸ hm.trans_le (V.period_le_domain _))

variable {s : ℕ} {L : (model F).ImmersedPlot (whole (Space F)) x s}
    (D : V.ArithmeticPatch L) (P : ProjectiveModel.FieldProjection (stable_of_algebraic hp) L)

include hm hx in
theorem transported_projector_two :
    (D.projectorPatch (B:=ClosedFamily.plane F)).transported P (V.gradingVector x) =ᶠ[𝓝 0]
      fun _ => V.gradingVector x :=
  D.transported_projector_of_top (B:=ClosedFamily.plane F) P (pointLieSpace_two_of_transcendental hp hm hx)

include hm hx in
theorem allConjugatesMatch_two :
    (D.projectorPatch (B:=ClosedFamily.plane F)).AllConjugatesMatch P (V.gradingVector x) :=
  (D.projectorPatch (B:=ClosedFamily.plane F)).allConjugatesMatch_of_regular P
    (D.regular_projector_of_top (B:=ClosedFamily.plane F) P (pointLieSpace_two_of_transcendental hp hm hx))

include hm hx in
theorem projectorMatch_two :
    (D.projectorPatch (B:=ClosedFamily.plane F)).FirstOrderMatch P (V.gradingVector x) ∧
      (D.projectorPatch (B:=ClosedFamily.plane F)).FirstOrderReal P (V.gradingVector x) :=
  D.projectorMatch_of_top (B:=ClosedFamily.plane F) P (pointLieSpace_two_of_transcendental hp hm hx)

end AffineLine
end
end ZilberPink.Coordinates
