import ZilberPink.FlagDegreeGrowth
import ZilberPink.LogDegreeVariation
import ZilberPink.PlaneBundleProfile

/-!
# Orders of the change from a local end basis to the split frame
-/

namespace ZilberPink.Coordinates.FlagDegree

open Matrix Filter HodgeMinors PlaneBundle PlaneVariation
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r b : ℕ}

private theorem zpow_bound {i : ℤ} (hi : i ≤ (b:ℤ)) {t : ℂ} (ht : t ≠ 0) (hu : ‖t‖ ≤ 1) :
    ‖t‖^b * ‖t^(-i)‖ ≤ 1 := by
  have he : ((b:ℤ) - i) = (((b:ℤ)-i).toNat:ℤ) := by omega
  rw [← norm_pow,← norm_mul,← zpow_natCast t b,← zpow_add₀ ht,← sub_eq_add_neg,he,zpow_natCast,norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hu

private theorem scale_inv {t : ℂ} (ht : t ≠ 0) (a : Fin r → ℤ) :
    (diagonal (fun j => t^(a j)))⁻¹ = diagonal (fun j => t^(-a j)) := by
  apply inv_eq_left_inv
  rw [diagonal_mul_diagonal,← diagonal_one]
  congr 1
  ext j
  rw [_root_.zpow_neg,inv_mul_cancel₀ (zpow_ne_zero _ ht)]

theorem mild_split {A : Atlas r} (D : A.Splitting) (hb : ∀ i, D.degree i ≤ (b:ℤ)) :
    Mild (fun t => (D.frame.F t⁻¹)⁻¹ * A.B A.last t⁻¹) b := by
  obtain ⟨C,hC,h⟩ := Mild.of_continuous ((analytic_inv_frame_at D.invertible).comp D.regular.1).continuousAt
  refine ⟨C,hC,?_⟩
  filter_upwards [h,D.scaled,A.exterior_inv,eventually_disk] with t ht he hi hu i j
  have hh : (D.frame.F t⁻¹)⁻¹ * A.B A.last t⁻¹ = diagonal (fun j => t^(-D.degree j)) * (D.K t)⁻¹ := by
    rw [← scale_inv hu.1,← Matrix.mul_inv_rev,← he,Matrix.mul_inv_rev,
      nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (A.basis _ _ hi))]
  rw [hh,diagonal_mul,norm_mul,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (zpow_bound (hb i) hu.1 hu.2.le) (norm_nonneg _)).trans
    (by simpa only [pow_zero,Function.comp_apply] using ht i j)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {P : Finset ℂ}
    {f : ℂ → X} {V : Variation M r} {hf : Curve M P f}

def width (r m : ℕ) := r*(3*m+2)

theorem reverse_bound (D : (V.planeAtlas hf).Splitting) (q : Pole P) :
    Mild (fun t => Global.reverse D.frame (.inr q) (q.back t)) (width r P.card) := by
  cases q with
  | none =>
    apply mild_split D
    intro i
    simpa [width] using (abs_le.mp (degree_bound D i)).2
  | some p =>
    have hp : p.val ∈ V.logChart P f (.inr (some p)) := Pole.center p.property
    have ha := Global.reverse_analytic D.frame hp
    have hh : AnalyticAt ℂ (fun t => Global.reverse D.frame (.inr (some p)) (p.val + t)) 0 :=
      ha.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero _)
    exact (Mild.of_continuous hh.continuousAt).mono (Nat.zero_le _)

end
end ZilberPink.Coordinates.FlagDegree
