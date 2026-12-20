import ZilberPink.PlaneBracketGauge
import ZilberPink.PlaneBracketSplit

/-! Degree bounds for bilinear operations in polynomially adapted split frames. -/

namespace ZilberPink.Coordinates.PlaneVariation

open PlaneFlag Fuchsian Matrix
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d b : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {f : ℂ → X} {V : Variation M d} {hf : Curve M P f} (F : Global V hf)
    (B : PolMat d) (hn : ∀ z, (evaluate B z).det ≠ 0) (J : Operation d)

theorem Global.reframe_transformed (z : ℂ) (j : Fin d) :
    (F.reframe B hn).transformed J (Pi.single j 1) z =
      (evaluate B z)⁻¹ * (∑ i, evaluate B z i j • F.transformed J (Pi.single i 1) z) * evaluate B z := by
  change J.transform (F.F z * evaluate B z)⁻¹ _ = _
  rw [Matrix.mul_inv_rev,J.transform_prod,nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hn z))]
  have he : (evaluate B z).mulVec (Pi.single j 1) = ∑ i, evaluate B z i j • Pi.single i (1:ℂ) := by
    ext k
    simp [mulVec,dotProduct,Pi.single_apply,Finset.sum_apply]
  rw [he]
  simp only [Global.transformed,Operation.transform,mulVec_sum,mulVec_smul,map_sum,map_smul,
    Matrix.mul_sum,Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_smul]

theorem Global.bounded_transformed (D : (V.planeAtlas hf).Splitting) (hb : DegreeLE B b)
    (h : J.Flat V) (j : Fin d) :
    ∃ N : PolMat d, DegreeLE N (P.card + 1 + 3*d*(3*P.card+2) + (d+2)*b) ∧
      ∀ z ∉ P, evaluate N z = poles P z • (Global.reframe D.frame B hn).transformed J (Pi.single j 1) z := by
  let F : Global V hf := D.frame
  choose L hL he using J.bounded_split D h
  change ∀ i, DegreeLE (L i) (P.card + 1 + 3*d*(3*P.card+2)) at hL
  change ∀ i z, z ∉ P → evaluate (L i) z = poles P z • F.transformed J (Pi.single i 1) z at he
  obtain ⟨R,hR,hr⟩ := hb.inverse hn
  refine ⟨R * (∑ i, B i j • L i) * B,?_,fun z hz => ?_⟩
  · have ht := DegreeLE.sum (fun i => (hL i).smul (hb i j))
    exact ((hR.mul ht).mul hb).mono (le_of_eq (by ring))
  rw [evaluate_mul,evaluate_mul,hr,evaluate_sum,F.reframe_transformed B hn J z j]
  have hv (i : Fin d) : evaluate (B i j • L i) z =
      poles P z • (evaluate B z i j • F.transformed J (Pi.single i 1) z) := by
    rw [evaluate_smul,he i z hz,smul_comm]
    rfl
  simp only [hv,← Finset.smul_sum,mul_smul_comm,smul_mul_assoc]

end
end ZilberPink.Coordinates.PlaneVariation
