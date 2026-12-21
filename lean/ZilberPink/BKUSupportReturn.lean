import ZilberPink.BKUSupportRank

/-!
# Loop continuation for a projected flag velocity

Only loops in the generic group have to fix the projector.
With full infinitesimal monodromy, their Zariski closure is the
generic group.
-/

namespace ZilberPink.Fuchsian.Realization

open Filter Coordinates AffineLine Matrix CurveSymmetry
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {A : ℂ → Mat r} {V : Variation (model P) r}
    (R : Realization V A) (x : Space P) (E : Mat r)

def projected (t : ℂ) := R.conjugation x E t * A t * R.conjugation x E t

theorem analytic_projected : AnalyticAt ℂ (R.projected x E) (coord x) :=
  ((R.analytic_conjugation x E).mul (R.analytic_connection (coord_notMem x))).mul (R.analytic_conjugation x E)

/-- The matrices whose actions are collinear with the projected velocity
modulo the flag stabilizer on the germ. -/
def projectedSymmetries : Submodule ℂ (Mat r) where
  carrier := {S | ∀ᶠ t in 𝓝 (coord x), minors V.label (R.C x t) (R.projected x E t) S = 0}
  zero_mem' := Eventually.of_forall fun _ => map_zero _
  add_mem' h k := (h.and k).mono fun t ht => by rw [map_add,ht.1,ht.2,add_zero]
  smul_mem' c _ h := h.mono fun t ht => by rw [map_smul,ht,smul_zero]

theorem normalizes_projectedSymmetries {z : Space P} (hs : V.FullMonodromyLie (smooth P) z)
    (hc : ∀ T ∈ V.genericGroup x, Commute E T) :
    V.genericGroup x ⊆ normalizer (R.projectedSymmetries x E) := by
  rw [← hs.genericLoops_dense x]
  apply matrixClosure_le_complex_normalizer
  intro e he S hS
  let B := fun (t : ℂ) (C : Mat r) => (C*E*C⁻¹)*A t*(C*E*C⁻¹)
  have hB (z : ℂ) (hz : z ∉ P) (G : ℂ → Mat r) (hG : AnalyticAt ℂ G z) (hd : (G z).det ≠ 0) :
      AnalyticAt ℂ (fun t => B t (G t)) z := by
    have hu : AnalyticAt ℂ (fun t => G t * E * (G t)⁻¹) z :=
      (hG.mul analyticAt_const).mul (Infinitesimal.analytic_inv_family hG hd)
    exact (hu.mul (R.analytic_connection hz)).mul hu
  have hh := R.return_zero x (K := fun t C => minors V.label C (B t C) S)
    (fun z hz G hG hd => analytic_minors _ _ hG hd (hB z hz G hG hd)) hS he.2
  have hE : e.l * E * e.v = E := by
    rw [← (hc e.l he.1.2).eq,mul_assoc,e.lv,mul_one]
  have hu (C : Mat r) : (C * e.l) * E * (C * e.l)⁻¹ = C * E * C⁻¹ := by
    calc
      _ = C * (e.l * E * e.v) * C⁻¹ := by simp only [Matrix.mul_inv_rev, Matrix.inv_eq_right_inv e.lv,mul_assoc]
      _ = _ := by rw [hE]
  change ∀ᶠ t in 𝓝 (coord x), minors V.label (R.C x t) (R.projected x E t) (e.act S) = 0
  filter_upwards [hh] with t ht
  rw [minors_mul] at ht
  simpa only [B,hu,projected,conjugation] using ht

/-- The subspace of matrices preserving every flag of the germ. -/
def stationarySymmetries : Submodule ℂ (Mat r) where
  carrier := {S | ∀ᶠ t in 𝓝 (coord x), R.conjugation x S t ∈ parabolicSpace V.label 1}
  zero_mem' := Eventually.of_forall fun _ => by simp [conjugation]
  add_mem' h k := (h.and k).mono fun t ht => by
    simpa only [conjugation,mul_add,add_mul] using (parabolicSpace V.label 1).add_mem ht.1 ht.2
  smul_mem' c _ h := h.mono fun t ht => by
    simpa only [conjugation,mul_smul_comm,smul_mul_assoc] using (parabolicSpace V.label 1).smul_mem c ht

theorem normalizes_stationarySymmetries :
    V.algebraicMonodromy x ⊆ normalizer (R.stationarySymmetries x) := by
  apply matrixClosure_le_complex_normalizer
  intro e he S hS
  let f := LinearMap.toContinuousLinearMap (lowerCoordinates V.label 1)
  have hh := R.return_zero x (K := fun _ C => f (C*S*C⁻¹))
    (fun _ _ C hc hd => (f.analyticAt _).comp ((hc.mul analyticAt_const).mul (Infinitesimal.analytic_inv_family hc hd)))
    (hS.mono fun _ h => (lowerCoordinates_eq_zero_iff V.label 1 _ (by simp)).mpr h) he
  change ∀ᶠ t in 𝓝 (coord x), R.conjugation x (e.act S) t ∈ parabolicSpace V.label 1
  filter_upwards [hh] with t ht
  apply (lowerCoordinates_eq_zero_iff V.label 1 _ (by simp)).mp
  change f (R.C x t * (e.l * S * e.v) * (R.C x t)⁻¹) = 0
  simpa only [Matrix.mul_inv_rev,Matrix.inv_eq_right_inv e.lv,mul_assoc] using ht

end
end ZilberPink.Fuchsian.Realization
