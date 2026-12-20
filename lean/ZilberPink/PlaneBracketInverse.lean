import ZilberPink.PlaneFlagFrame

/-! Degree bounds for changing a polynomial frame on the affine line. -/

namespace ZilberPink.Coordinates.PlaneFlag

open Matrix Polynomial
noncomputable section

variable {d b c : ℕ} {B C : PolMat d}

def DegreeLE (B : PolMat d) (b : ℕ) : Prop := ∀ i j, (B i j).natDegree ≤ b

theorem DegreeLE.mul (hb : DegreeLE B b) (hc : DegreeLE C c) : DegreeLE (B*C) (b+c) :=
  fun i j => natDegree_sum_le_of_forall_le Finset.univ _ fun k _ => natDegree_mul_le_of_le (hb i k) (hc k j)

theorem DegreeLE.smul {p : Polynomial ℂ} (hb : DegreeLE B b) (hc : p.natDegree ≤ c) :
    DegreeLE (p • B) (c+b) := fun i j => natDegree_mul_le_of_le hc (hb i j)

theorem DegreeLE.sub (hb : DegreeLE B b) (hc : DegreeLE C b) : DegreeLE (B-C) b :=
  fun i j => (natDegree_sub_le ..).trans (max_le (hb i j) (hc i j))

theorem DegreeLE.mono (hb : DegreeLE B b) (hc : b ≤ c) : DegreeLE B c := fun i j => (hb i j).trans hc

theorem DegreeLE.sum {I : Type} [Fintype I] {B : I → PolMat d} (h : ∀ i, DegreeLE (B i) b) :
    DegreeLE (∑ i, B i) b := by
  intro j k
  rw [Matrix.sum_apply]
  exact natDegree_sum_le_of_forall_le _ _ fun i _ => h i j k

theorem DegreeLE.det (hb : DegreeLE B b) : B.det.natDegree ≤ d*b := by
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  have hp : (∏ i, B (σ i) i).natDegree ≤ d*b := calc
    _ ≤ ∑ i, (B (σ i) i).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ _ : Fin d, b := Finset.sum_le_sum fun i _ => hb _ i
    _ = _ := by simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he | he
  · simpa [he] using hp
  simpa [he,Units.smul_def] using hp

theorem DegreeLE.adjugate (hb : DegreeLE B b) : DegreeLE B.adjugate (d*b) := by
  intro i j
  rw [Matrix.adjugate_apply]
  apply DegreeLE.det
  intro p q
  rw [Matrix.updateRow_apply]
  split
  · simp only [Pi.single_apply]
    split <;> simp
  exact hb p q

theorem evaluate_smul (p : Polynomial ℂ) (B : PolMat d) (z : ℂ) :
    evaluate (p • B) z = p.eval z • evaluate B z := Matrix.ext fun _ _ => Polynomial.eval_mul ..

theorem evaluate_mul (B C : PolMat d) (z : ℂ) :
    evaluate (B * C) z = evaluate B z * evaluate C z := Matrix.map_mul

theorem evaluate_sum {I : Type} [Fintype I] (B : I → PolMat d) (z : ℂ) :
    evaluate (∑ i, B i) z = ∑ i, evaluate (B i) z := map_sum (Polynomial.evalRingHom z).mapMatrix _ _

theorem DegreeLE.inverse (hb : DegreeLE B b) (hn : ∀ z, (evaluate B z).det ≠ 0) :
    ∃ C : PolMat d, DegreeLE C (d*b) ∧ ∀ z, evaluate C z = (evaluate B z)⁻¹ := by
  have hd : B.det.natDegree = 0 := by
    by_contra hh
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root B.det (degree_ne_of_natDegree_ne hh)
    exact hn z ((evaluate_det B z).trans hz)
  have he (z : ℂ) : (evaluate B z).det = B.det.coeff 0 := by
    rw [evaluate_det]
    conv_lhs => rw [eq_C_of_natDegree_eq_zero hd,eval_C]
  refine ⟨Polynomial.C ((B.det.coeff 0)⁻¹) • B.adjugate,?_,fun z => ?_⟩
  · exact fun i j => (natDegree_C_mul_le _ _).trans (hb.adjugate i j)
  rw [evaluate_smul,eval_C,← he z,show evaluate B.adjugate z = (evaluate B z).adjugate from
    (evalRingHom z).map_adjugate B]
  rw [Matrix.inv_def,Ring.inverse_eq_inv]

end
end ZilberPink.Coordinates.PlaneFlag
