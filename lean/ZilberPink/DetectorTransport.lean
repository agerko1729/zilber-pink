import ZilberPink.Detector
import ZilberPink.DetectorWeight
import ZilberPink.HodgeLocus
import ZilberPink.TorusReal

/-!
# From containment of point groups to the Hodge condition on one tensor

The test is made after *inverse* transport of the reference vector.
A compact, connected circle acts trivially on a stable real line.
To recover the whole Hodge torus we also need its scalar subgroup,
which is the same in all fibers of the given weight.
-/

namespace ZilberPink.Coordinates.Tensor

open Set

variable {r m k : ℕ} {w : ℤ} {a : Fin r → ℤ} {B D : Mat r}
variable {G : Set (Mat r)} {Q : Matrix (Fin r) (Fin r) ℚ}

theorem IntegralVec.real {I : Type} {v : I → ℂ} (hv : IntegralVec v) : star v = v := by
  funext i
  obtain ⟨z, hz⟩ := hv i
  change star (v i) = v i
  simp [← hz]

theorem IntegralVec.mulVec {I : Type} [Fintype I] {v : I → ℂ} (hv : IntegralVec v)
    {A : Matrix I I ℂ} (hA : FixedSpan.Integral A) : IntegralVec (A.mulVec v) := by
  choose n hn using hv
  choose p hp using hA
  intro i
  refine ⟨∑ j, p i j * n j, ?_⟩
  simp only [Int.cast_sum, Int.cast_mul, hp, hn, Matrix.mulVec, dotProduct]

/-- In every degree component, only equal Hodge indices occur. -/
def Balanced (w : ℤ) (a : Fin r → ℤ) (B : Mat r) (v : Word r m k → ℂ) : Prop :=
  ∀ s, weight w a s ≠ 0 → (rho m k B⁻¹).mulVec v s = 0

namespace LineDetector

variable (d : LineDetector G) (e : RationalChange r)

/-- Transport from the reference marking into the marking under test. -/
noncomputable def vector : Word r d.m d.k → ℂ := (rho d.m d.k e.v).mulVec d.v

theorem integral_vector (he : e.integral) : IntegralVec (d.vector e) :=
  d.integral.mulVec (rho_integral _ _ he.2)

theorem recover : (rho d.m d.k e.l).mulVec (d.vector e) = d.v := by
  rw [vector, Matrix.mulVec_mulVec, ← rho_mul, e.lv, rho_one, Matrix.one_mulVec]

theorem vector_ne : d.vector e ≠ 0 := by
  intro h
  apply d.ne
  rw [← d.recover e, h, Matrix.mulVec_zero]

theorem scalar_iff (T : Mat r) (c : ℂ) :
    (rho d.m d.k (e.act T)).mulVec d.v = c • d.v ↔
      (rho d.m d.k T).mulVec (d.vector e) = c • d.vector e := by
  rw [RationalChange.act, rho_mul, rho_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  change (rho d.m d.k e.l).mulVec ((rho d.m d.k T).mulVec (d.vector e)) = c • d.v ↔ _
  constructor
  · intro h
    have hh := congrArg (rho d.m d.k e.v).mulVec h
    rw [Matrix.mulVec_mulVec, ← rho_mul, e.vl, rho_one, Matrix.one_mulVec,
      Matrix.mulVec_smul] at hh
    exact hh
  · intro h
    rw [h, Matrix.mulVec_smul, d.recover]

/-- Recover both the circle and the scalar action in the reverse implication. -/
theorem containment_iff (he : e.integral) (hG : RationalGroup G)
    (hB : B.det ≠ 0) (hT : hodgeTorus w a B ⊆ G) (hD : Polarized w a Q D) :
    MapsTo e.act (pointGroup w a D) G ↔ Balanced w a D (d.vector e) := by
  unfold Balanced
  rw [← circle_fixed_iff w a hD.basis]
  constructor
  · intro h z hz hs
    let A := fun t => rho d.m d.k (torusOperator w a D t)
    refine circle_fixes_line A _ ?_ ?_ ?_ ?_ (d.vector_ne e)
      (d.integral_vector e he).real ?_ z hz hs
    · simp only [A, torusOperator_one w a D hD.basis, rho_one]
    · intro t u _ _ _ _
      simp only [A, torusOperator_mul w a D hD.basis, rho_mul]
    · intro i j
      apply (rho_torusOperator_continuousOn _ _ w a D i j).mono
      exact fun t ht => (norm_one_iff_star_inv t).mpr ht
    · exact fun t _ _ => rho_real _ _ (torusOperator_conj hD t)
    · intro t ht _
      have hm := h (torus_le_pointGroup w a D (torusOperator_mem w a D hD.basis ht))
      obtain ⟨_, c, _, hc⟩ := (d.detects _).mp hm
      exact ⟨c, (d.scalar_iff e _ c).mp hc⟩
  · intro h
    change pointGroup w a D ⊆ e.act ⁻¹' G
    apply pointGroup_le w a D (e.rational_preimage hG)
    rw [hodgeTorus_eq_range w a D hD.basis]
    rintro _ ⟨⟨z, hz⟩, rfl⟩
    change e.act (torusOperator w a D z) ∈ G
    have hx : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have hc : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hx
    let t := z / (‖z‖ : ℂ)
    obtain ⟨ht, hs⟩ := (norm_one_iff_star_inv t).mp (by simp [t, hx])
    have hcircle : e.act (torusOperator w a D t) ∈ G := by
      apply (d.detects _).mpr
      rw [e.det_act]
      refine ⟨torus_invertible w a D hD.basis (torusOperator_mem w a D hD.basis ht),
        1, one_ne_zero, (d.scalar_iff e _ _).mpr ?_⟩
      rw [one_smul, h t ht hs]
    have hscalar : e.act (torusOperator w a D ‖z‖) ∈ G := by
      have hm := hT (torusOperator_mem w a B hB hc)
      rw [torusOperator_real w a B hB _ hx] at hm
      rw [torusOperator_real w a D hD.basis _ hx, RationalChange.act,
        mul_smul_comm, mul_one, smul_mul_assoc, e.lv]
      exact hm
    have hm := hG.mul_mem _ hcircle _ hscalar
    rwa [← e.act_mul, ← torusOperator_mul w a D hD.basis,
      show t * (‖z‖ : ℂ) = z from div_mul_cancel₀ _ hc] at hm

end LineDetector
end ZilberPink.Coordinates.Tensor
