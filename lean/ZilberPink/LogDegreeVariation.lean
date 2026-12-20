import ZilberPink.LogDegreeResidues
import ZilberPink.PlaneBundleBirkhoff
import ZilberPink.PlaneVariationFuchsian
import ZilberPink.HodgeResidueSpectrum

/-!
# Uniform connection degrees for variation pullbacks to a punctured line
-/

namespace ZilberPink.Coordinates

open Matrix Filter HodgeMinors PlaneVariation LogDegree
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {f : ℂ → X} {V : Variation M r} {hf : Curve M P f}

theorem HodgeMinors.Residue.Normalized.strip {L : Mat r} (h : HodgeMinors.Residue.Normalized L) :
    Strip (turn⁻¹ • L) := by
  intro v c hv he
  have hh : L.mulVec v = (turn*c) • v := by
    rw [← smul_smul,← he,smul_mulVec,smul_smul,mul_inv_cancel₀ turn_ne,one_smul]
  obtain ⟨x,hx,hx',he⟩ := h v _ hv hh
  rw [mul_left_cancel₀ turn_ne he,Complex.ratCast_re,abs_of_nonneg (Rat.cast_nonneg.mpr hx)]
  exact_mod_cast hx'.le

namespace PlaneVariation

theorem Global.presentation (F : Global V hf) {a : Fin r → ℤ} {K : ℂ → Mat r}
    (he : F.degrees a K) (hn : (K 0).det ≠ 0) : Nonempty (Presentation P F.connection a) := by
  have hs (q : Pole P) : Strip (turn⁻¹ • (V.endBasis hf q).G.D.L) :=
    (V.endBasis hf q).G.D.normalized.strip
  refine presentation_of_residues (fun _ hz => F.analytic_connection hz) ?_ F.residue_infinity
    (hs none) ?_ (frobenius_analytic he.1) hn
  · intro p hp
    let q : Pole P := some ⟨p,hp⟩
    have hi : p ∈ V.logChart P f (.inr q) := Pole.center hp
    exact ⟨_,_,frobenius_analytic (F.gauge_analytic hi),F.gauge_det hi,hs q,F.residue_finite hp⟩
  filter_upwards [he.2] with t ht
  ext i j
  rw [LogDegree.scale,mul_diagonal,mul_comm]
  exact ht i j

theorem degree_bound (D : (V.planeAtlas hf).Splitting) (i : Fin r) :
    |D.degree i| ≤ (r:ℤ)*(3*P.card+2) :=
  (Global.presentation D.frame D.regular D.invertible).some.bound i

end PlaneVariation

theorem Variation.exists_bounded_connection (V : Variation M r) (h : Curve M P f) :
    ∃ (F : Global V h) (B : Matrix (Fin r) (Fin r) (Polynomial ℂ)),
      (∀ i j, (B i j).natDegree ≤ P.card + 2*r*(3*P.card+2)) ∧
      ∀ t ∉ P, B.map (Polynomial.evalRingHom t) = Fuchsian.poles P t • F.connection t := by
  obtain ⟨D⟩ := (V.planeAtlas h).exists_splitting
  exact ⟨D.frame,(Global.presentation D.frame D.regular D.invertible).some.numerator⟩

end
end ZilberPink.Coordinates
