import ZilberPink.LegendreReciprocalEuler
import ZilberPink.LegendreReciprocalLoops
import ZilberPink.EulerArithmetic

/-!
# The moving adjoint on the reciprocal curve
-/

namespace ZilberPink.Legendre.Reciprocal

open Set Function Filter Coordinates AffineLine Fuchsian
open scoped Matrix.Norms.Frobenius Topology
noncomputable section

def coefficients (z : ℂ) : Mat 4 := HodgeSum.block (affineSystem 0 1 z) (rightSystem z)

def pairRealization : Realization system coefficients := leftRealization.directSum rightRealization rfl

variable {s : ℕ} (E : IntegralEmbedding (4*4) s)

def connection (z : ℂ) : Mat s := E.L * EndHodge.ad (coefficients z) * E.A

theorem connection_eq (z : ℂ) : connection E z = movingSystem E 0 1 (1/2) 2 z +
    (z-(-1))⁻¹ • (-(E.ad (RR residueZero) + E.ad (RR residueOne))) := by
  let L := Transvection.blocks 2 2
  have he : (affineSystem 0 1 z,rightSystem z) = (affineSystem 0 1 z,affineSystem (1/2) 2 z) +
      (z-(-1))⁻¹ • (-(((0:Mat 2),residueZero)+((0:Mat 2),residueOne))) := by
    apply Prod.ext <;> simp [rightSystem]
  rw [connection,movingSystem,← E.ad_apply,← E.ad_apply]
  change (E.ad.comp L) (affineSystem 0 1 z,rightSystem z) = _
  rw [he,map_add,map_smul,map_neg,map_add]
  rfl

theorem logCoefficients : LogCoefficients poles (connection E) := by
  rw [show connection E = _ from funext (connection_eq E)]
  exact (movingSystem_logCoefficients E poles 0 1 (1/2) 2).add (LogCoefficients.pole (-1) _)

theorem equivariant : Equivariant poles (connection E) := by
  intro σ z _
  ext i j
  change connection E (σ z) i j = σ (connection E z i j)
  obtain ⟨ha,hb,hc,hd⟩ := algebraic_residues E i j
  simp [connection_eq,movingSystem_residues,σ.fix ha,σ.fix hb,σ.fix hc,σ.fix hd,map_ofNat]

variable {z : Line} (D : system.MonodromySplit (smooth poles) z)

theorem preserves : (pairRealization.based (smooth poles) z).endomorphisms.Preserves D.E :=
  leftRealization.independent_preserves rightRealization rfl (first_loop z) (second_loop z) D

def movingRealization : Realization D.moving.variation (connection D.E) :=
  pairRealization.moving D (preserves D)

theorem movingRealization_bracket :
    (movingRealization D).bracket (D.E.br ℂ) = fun _ => D.E.br ℂ :=
  pairRealization.moving_bracket D (preserves D)

theorem movingRealization_arithmetic :
    LogarithmicEnds poles (connection D.E) ∧ Equivariant poles (connection D.E) ∧
      EquivariantBracket ((movingRealization D).bracket (D.E.br ℂ)) := by
  rw [movingRealization_bracket]
  exact ⟨(logCoefficients D.E).logarithmicEnds,equivariant D.E,constant_bracket D.E⟩

theorem movingRealization_filtration (x : Line) (p : ℤ) :
    (movingRealization D).filtration x p =
      D.E.A.mulVec ⁻¹' step (EndHodge.label (Fin.append UpperCharts.label UpperCharts.label)) 1 p :=
  pairRealization.moving_filtration D (preserves D)
    (fun q => leftRealization.directSum_standard rightRealization rfl x q
      (left.affineRealization_filtration left_ends x q) (rightRealization_filtration x q)) p

theorem movingRealization_flag :
    ∃ F : Mat D.s, F.det ≠ 0 ∧ (∀ i j, IsAlgebraic ℚ (F i j)) ∧
      ∀ u p, (movingRealization D).filtration u p = step D.moving.variation.label F p := by
  let C := movingRealization D
  let W := D.moving.variation
  let T := C.C z (coord z) * W.H z z
  have hd : T.det ≠ 0 := by
    unfold T
    rw [Matrix.det_mul]
    exact mul_ne_zero (C.det z) (W.polarized z z (W.covers z)).basis
  have he (p : ℤ) := (C.filtration_step z p).symm.trans (movingRealization_filtration D z p)
  obtain ⟨F,hf,hg,ht⟩ := D.E.exists_algebraic_flag _ _ T hd he
  exact ⟨F,hf,hg,fun u p => (movingRealization_filtration D u p).trans
    ((he p).symm.trans (ht p).symm)⟩

end
end ZilberPink.Legendre.Reciprocal
