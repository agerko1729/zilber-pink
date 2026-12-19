import ZilberPink.RayDegreeMatrix

/-!
# Polynomial dependence for nilpotent phase matrices
-/

namespace ZilberPink.Coordinates.JointCusp.RayDegree

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix NormedSpace HodgeMinors
open scoped Matrix.Norms.Elementwise
variable {k d r : ℕ} {R : ℝ}

def Z (x : Args k d) (Y : Fin k → ℝ) : Vec k := fun i => x.2 i + (Y i : ℂ)*Complex.I

@[simp] theorem Z_arg (z : Vec k) (u : Vec d) : Z (arg z u) (Y z) = z :=
  funext fun i => Complex.re_add_im (z i)

theorem poly_Z (i : Fin k) : Polynomial (d := d) (fun x Y => Z x Y i) R := by
  have h : Polynomial (fun (x : Args k d) _ => (x.2 i : ℂ)) R :=
    Polynomial.coeff fun x _ => (Complex.ofRealCLM.analyticAt _).comp
      (analyticAt_pi_iff.mp (analyticAt_snd (p := (0,x))) i)
  exact h.add ((Polynomial.coord i).mul (Polynomial.const Complex.I))

theorem poly_phase (N : Mat r) (hn : IsNilpotent N) {f : Expr k d} (hf : Polynomial f R) :
    PolyMat (fun x Y => phase N (f x Y)) R := by
  obtain ⟨m,hm⟩ := hn
  have hp (z : ℂ) : phase N z = ∑ j ∈ Finset.range m, ((j.factorial:ℂ)⁻¹ * z^j) • N^j := by
    rw [phase,exp_eq_tsum ℂ]
    dsimp only
    rw [tsum_eq_sum (s := Finset.range m)]
    · exact Finset.sum_congr rfl fun j _ => by rw [smul_pow,smul_smul]
    intro j hj
    rw [smul_pow,pow_eq_zero_of_le (le_of_not_gt (mt Finset.mem_range.mpr hj)) hm,smul_zero,smul_zero]
  intro i j
  simp_rw [hp,Matrix.sum_apply]
  exact Polynomial.sum fun p _ =>
    ((Polynomial.const (p.factorial:ℂ)⁻¹).mul (hf.pow p)).mul (Polynomial.const ((N^p) i j))
end
end ZilberPink.Coordinates.JointCusp.RayDegree
