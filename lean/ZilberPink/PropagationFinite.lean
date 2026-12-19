import ZilberPink.PropagationMatrices
import ZilberPink.PropagationRestriction
import ZilberPink.CharacterOpenImage

/-!
# Finite orbit on the marked line gives finite orbit on the original spread
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ProjectiveModel.LineRestriction

open Energy.Characters Arithmetic DirectImage

variable {A : ModelObj} (R : A.M.LineRestriction) (x : R.curve.C.X)
    (D : FaithfulSpread A (R.curve.f x)) (E : FaithfulSpread R.curve.C x)
    {q : ℕ} (F : Family E.T.M.Points q)

namespace Transport
variable {R x D E F} (T : Transport R x D E F) {r : ℕ} (V : Variation A.M r)

variable [LocPathConnectedSpace E.T.M.Points]

def α := (F.splitExact (E.T.M.point E.b)).conjugation.comp T.plane

private theorem finite_plane (hf : (F.stabilizer (T.label V)).FiniteIndex) :
    (traceOrbit T.α (matrixTrace (T.ρQ V))).Finite := by
  let b := E.T.M.point E.b
  have hi : ((F.sheets ℤ).reached (T.label V) b).Finite := by
    have h := Subgroup.finiteIndex_iff.mp hf
    rw [F.index_eq_card] at h
    exact finite_of_ncard_ne_zero h
  have hj : (traceOrbit (F.splitExact b).conjugation (fun a => (T.ρ V a).trace)).Finite := by
    rw [← F.reached_total b (r := R.q*r) (t := fun a => (T.ρ V a).trace) ⟨T.ρ V,fun _ => rfl⟩]
    exact hi
  refine (hj.image fun g => (Int.castRingHom ℚ) ∘ g).subset ?_
  rintro _ ⟨u,rfl⟩
  refine ⟨_,mem_range_self (T.plane u),funext fun z => ?_⟩
  exact AddMonoidHom.map_trace _ _

theorem finiteTraceOrbit (hf : (F.stabilizer (T.label V)).FiniteIndex) : D.FiniteTraceOrbit V := by
  apply (finite_traceOrbit_iff_pull _ _ T.base T.finite).mpr
  let W := insertAt (r := r) (K := ℚ) (R.charts.mark x)
  refine finite_traceOrbit_of_curve T.α E.splitExact.conjugation (D.splitExact.conjugation.comp T.base)
    T.i (R.curve.regular.loops x) (R.curve.loops_at x) (T.ρQ V) _ ?_ ?_ (T.separates V)
    (Matrix.toLin' W) (insertAt_injective _) ?_ (T.finite_plane V hf)
  · intro b c
    rw [T.plane_comp]
    rfl
  · intro b c
    rw [T.base_comp]
    rfl
  intro c w
  change W.mulVec _ = (T.ρQ V (T.i c)).mulVec (W.mulVec w)
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  exact congrArg (fun A : Matrix (Fin (R.q*r)) (Fin r) ℚ => A.mulVec w) (T.mark V c)

end Transport

end ProjectiveModel.LineRestriction

end
end ZilberPink.Coordinates
