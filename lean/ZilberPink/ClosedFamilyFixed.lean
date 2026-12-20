import ZilberPink.TotalFamilySimple
import ZilberPink.NFFixedPart
import ZilberPink.ReturnTraceSpan
import ZilberPink.CharacterVariation
import ZilberPink.ClosedFamilyPlane

/-! Absence of fixed endomorphisms in positive degree places the
reference torus in the span of the monodromy. -/

namespace ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered

open Set Filter Function Matrix Coordinates ClosedFamily PathCover AffineLine BoundaryFamily
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open TotalFamily EndHodge

variable {P : Finset ℂ} {x : punctured P} {V : Variation (model P) r}

theorem fixed_torus_of_noHigh {z : AffineLine.Space P} (hw : V.weight = 0) (hv : NoHighFixed V z)
    {v : Vec r} (hf : Fixed V z v) {t : ℂ} (ht : t ≠ 0) :
    (torusOperator V.weight V.label (V.H z z) t).mulVec v = v := by
  have h := V.polarized _ _ (V.covers z)
  have he : V.FiniteMonodromyOrbit z v := by
    apply (Set.finite_singleton v).subset
    rintro _ ⟨e,he,rfl⟩
    exact hf e he
  have hu (p : ℤ) := hodgeComponent_mem V.label (V.H z z) v p
  have hm (p : ℤ) : Fixed V z (hodgeComponent V.label (V.H z z) v p) := fun e h' => by
    rw [V.monodromy_hodgeComponent_smooth (smooth P) he h',hf e h']
  rw [←sum_hodgeComponent V.label h.basis v,Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p = 0
  · subst p
    simpa only [hw,zpow_zero,one_smul] using (weightZero_piece_iff h.basis _ _).mp (hu 0) t ht
  have hh : hodgeComponent V.label (V.H z z) v p = 0 := by
    rcases lt_or_gt_of_ne hp with hn | hn
    · have h' := h.realForm _ _ (hu p)
      have he' := hv _ (hm p).conj (piece_le_step (by omega) h')
      simpa only [star_star,star_zero] using congrArg star he'
    exact hv _ (hm p) (piece_le_step (by omega) (hu p))
  rw [hh,mulVec_zero]

theorem torus_mem_span_of_noHigh (hv : NoHighFixed V.endomorphisms (ClosedFamily.mark x)) {t : ℂ} (ht : t ≠ 0) :
    torusOperator V.weight V.label (V.H (ClosedFamily.mark x) (ClosedFamily.mark x)) t ∈
      Submodule.span ℂ (Set.range (V.loopMatrices (classicalLine P) x)) := by
  let z := ClosedFamily.mark x
  let ρ := V.loopMatrices (classicalLine P) x
  let B := torusOperator V.weight V.label (V.H z z) t
  have hd := (V.polarized _ _ (V.covers z)).basis
  have hB : B.det ≠ 0 := torus_invertible _ _ _ hd (torusOperator_mem _ _ _ hd ht)
  haveI : (Arithmetic.matrixRep ρ).IsSemisimpleRepresentation := Energy.Characters.semi_loops ⟨P,x⟩ V
  apply Arithmetic.matrix_mem_span_of_commutant ρ B
  intro Y hY
  have hf : Fixed V.endomorphisms z (pack Y) := by
    apply (fixed_end_iff _).mpr
    intro e he
    obtain ⟨g,hg⟩ := (V.loopMatrices_range (classicalLine P) x).superset ⟨e,he,rfl⟩
    rw [unpack_pack,←hg]
    exact hY g
  have hh := fixed_torus_of_noHigh rfl hv hf ht
  rw [V.endomorphisms_torusOperator (V.covers z) ht] at hh
  have h : B * Y * B⁻¹ = Y := by
    simpa only [action,unpack_mulVec,unpack_pack] using congrArg unpack hh
  exact (Matrix.nonsing_inv_mul_cancel_right B (B*Y) (isUnit_iff_ne_zero.mpr hB)).symm.trans (congrArg (· * B) h)

end
end ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered
