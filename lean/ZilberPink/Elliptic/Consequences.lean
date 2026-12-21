import ZilberPink.ComparisonMovingConclusion
import ZilberPink.ComparisonTensorTests
import ZilberPink.Elliptic.Estimate
import ZilberPink.LegendreAutValues
import ZilberPink.LegendreDeltaIntegral

/-!
# Arithmetic height comparison for integral elliptic variations

The comparison holds in every fixed power, including with fixed
factors. The height bound depends on the subvariety. Finiteness
still requires the interior and boundary estimates stated below.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates Factors ModelObj
noncomputable section

theorem cube_height_comparison : cubic.V.HasHeightComparison :=
  determinantBound_iff_cube_comparison.mp determinantBound

/-- One marking and one family of exponents work for all subvarieties
defined over the algebraic numbers. The chart cost varies with `Z`. -/
theorem ellipticSum_bases {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n k : ℕ} {M : ProjectiveModel X n} {W : Fin k → Variation M 2}
    (h : ∀ i, (W i).IsElliptic) (hs : M.Smooth) (hM : M.StableOverAlgebraics) :
    ∃ (Q : Matrix (Fin (ellipticSum h).r) (Fin (ellipticSum h).r) ℚ) (N : ℕ → ℕ → ℕ) (t : ℕ),
      ∀ Z : Subvariety X, Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
        (ellipticSum h).V.intrinsicHeight Z ≤ (2+M.chartCost Z)^t ∧ ∀ y ∈ (Z : Set X),
          (ellipticSum h).V.dimPointLie y = (ellipticSum h).V.data.g Z →
          (ellipticSum h).V.MarkedBasisBound Q y (fun m j => (2+M.chartCost Z)^N m j) :=
  ellipticSum_subvariety_bases h hs hM determinantBound

theorem ellipticSum_comparison (D B : ModelObj) (hD : D.M.StableOverAlgebraics)
    (hB : B.M.StableOverAlgebraics) {s : ℕ} {V : Fin s → Variation B.M 2}
    (h : ∀ i, (V i).IsElliptic) (k : ℕ) :
    (D.joint B (ellipticSum h) k).V.HasHeightComparison :=
  ellipticSum_heightComparison_power D B hD hB h determinantBound k

/-- The remaining inputs for the moving-part argument are explicit. -/
theorem ellipticSum_finite_of_patches_boundary (B : ModelObj) (hB : B.M.StableOverAlgebraics)
    {s : ℕ} {V : Fin s → Variation B.M 2} (h : ∀ i, (V i).IsElliptic)
    {z : B.X} (E : (ellipticSum h).V.MonodromySplit B.smooth z)
    (ht : ∀ k, let S := origin.power B k
      let W := (origin.joint B E.moving.weighted k).V
      ∀ A, Chow.DefinedOverAlgebraics S.M.chow A → W.HasDropJetPatches A ∧ S.OptimalBoundaryComparison W A) :
    B.ArithmeticJointFinite (ellipticSum h) :=
  ellipticSum_jointFinite_of_moving B hB h E cube_height_comparison ht

end
end ZilberPink.Legendre.IsogenyHeight

/-!
## Every positive match index occurs

Fix an algebraic non-CM Legendre parameter with period `z`.
Dilation to `m*z` has determinant `m`. Nonquadraticity forces
the determinant of every other match to be a multiple of `m`.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open CM Coordinates.UpperCharts
noncomputable section

private theorem dilate_dvd {z : ℂ} (hz : 0 < z.im) (hq : ¬QuadraticSlope z)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {A : MatZ}
    (hA : A.det = n) (hf : frac A z = m*z) : m ∣ n := by
  have hp : 0 < A.det := hA.symm ▸ Nat.cast_pos.mpr hn
  have he := (div_eq_iff (row_ne hp hz)).mp hf
  unfold row at he
  have hc : A 1 0 = 0 := by
    by_contra h
    have h₁ : (A 1 0 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr h
    have h₂ : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    apply hq
    refine ⟨((A 0 0 : ℚ)-m*A 1 1)/(m*A 1 0), (A 0 1 : ℚ)/(m*A 1 0), ?_⟩
    push_cast
    field_simp
    linear_combination -he
  have hi : (A 0 0 : ℝ)*z.im = ((m:ℝ)*A 1 1)*z.im := by
    simpa [hc,Complex.mul_im,mul_right_comm] using congrArg Complex.im he
  have ha : A 0 0 = (m:ℤ)*A 1 1 := by exact_mod_cast mul_right_cancel₀ hz.ne' hi
  have hd : (m:ℤ) ∣ (n:ℤ) := by
    refine ⟨(A 1 1)^2, ?_⟩
    rw [←hA,Matrix.det_fin_two,ha,hc]
    ring
  exact_mod_cast hd

/-- The first parameter may be fixed while the least determinant
ranges over all positive integers. -/
theorem exists_matchIndex {x : ℂ} (hx : x ∉ twice) (hn : x ∉ exceptional)
    (ha : IsAlgebraic ℚ x) {m : ℕ} (hm : 0 < m) :
    ∃ y : ℂ, y ∉ twice ∧ IsAlgebraic ℚ y ∧ matchIndex x y = m := by
  let z := (Patch.pick x).value x
  have h := PlaneGraph.mem_pick hx
  have hz : 0 < z.im := (Patch.pick x).positive_value h
  have hj : Delta.J z + 768 = jInvariant x := Delta.J_patch _ h
  have hq : ¬QuadraticSlope z := by
    have ht : x ≠ 0 ∧ x ≠ 1 := by simpa [twice] using hx
    exact fun he => hn ⟨ht.1,ht.2,he⟩
  have hw : 0 < ((m:ℂ)*z).im := by simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hm) hz
  obtain ⟨y,h₀,h₁,hy⟩ := exists_jInvariant (Delta.J (m*z) + 768)
  have hy' : y ∉ twice := by simp [twice,h₀,h₁]
  have hd : Correspondence m (jInvariant x) (jInvariant y) := by
    rw [←hj,hy,correspondence_iff_frac hm hz hw]
    exact ⟨!![(m:ℤ),0;0,1], by simp [Matrix.det_fin_two], by simp [frac,row]⟩
  have he := (periodMatch_iff_correspondence hx hy').mpr ⟨m,hm,hd⟩
  refine ⟨y,hy',(he.algebraic_iff hx hy').mp ha,le_antisymm (Nat.sInf_le ⟨hm,hd⟩) ?_⟩
  obtain ⟨hk,hh⟩ := matchIndex_spec hx hy' he
  rw [←hj,hy,correspondence_iff_frac hk hz hw] at hh
  obtain ⟨A,hA,hf⟩ := hh
  exact Nat.le_of_dvd hk (dilate_dvd hz hq hm hk hA hf)

theorem exists_matchIndex_three {m : ℕ} (hm : 0 < m) :
    ∃ y : ℂ, y ∉ twice ∧ IsAlgebraic ℚ y ∧ matchIndex 3 y = m := by
  have hn := rational_exceptional_iff 3
  norm_num at hn
  exact exists_matchIndex (by norm_num [twice]) hn
    (by simpa using isAlgebraic_nat (R:=ℚ) (A:=ℂ) 3) hm

end
end ZilberPink.Legendre.IsogenyHeight
