import ZilberPink.IntegerCertificateMatrices
import ZilberPink.IntegerCertificateProjection

/-!
# Polynomial membership criterion for a matrix identity after specialization
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix
namespace LinearCertificate
variable {E F G T : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    [Fintype T]

variable {K : Type} [CommRing K] (φ : K →+* ℂ)
    (A : Matrix F E K) (B : Matrix G E K) (D : Matrix G T K)

/-- All witnesses lie in the original ring. Membership in the
specified ideal is the only required test on its elements. -/
def OverIdeal (I : Ideal K) : Prop :=
  ∃ c ∉ I, ∃ (X : Matrix T E K) (Y : Matrix G F K),
    ∀ i j, (D * X + Y * A - c • B) i j ∈ I

omit [Fintype E] [DecidableEq E] [DecidableEq F] in
theorem specialize_identity (c : K) (X : Matrix T E K) (Y : Matrix G F K) :
    (∀ i j, (D*X + Y*A - c • B) i j ∈ RingHom.ker φ) ↔
    D.map φ * X.map φ + Y.map φ * A.map φ = φ c • B.map φ := by
  have he (i j) : φ ((D*X + Y*A - c • B) i j) =
      (D.map φ * X.map φ + Y.map φ * A.map φ) i j - (φ c • B.map φ) i j := by
    simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.mul_apply,Matrix.map_apply,Matrix.smul_apply,
      smul_eq_mul,map_sub,map_add,map_sum,map_mul]
  constructor
  · intro h
    exact Matrix.ext fun i j => sub_eq_zero.mp ((he i j).symm.trans (h i j))
  intro h i j
  change φ _ = 0
  rw [he,h,sub_self]

variable [Fintype G]

theorem overIdeal_iff :
    OverIdeal A B D (RingHom.ker φ) ↔
      (A.map φ).mulVecLin.ker.map (B.map φ).mulVecLin ≤ (D.map φ).mulVecLin.range := by
  rw [factor_iff]
  constructor
  · rintro ⟨c,hc,X,Y,h⟩
    have he := (specialize_identity φ A B D c X Y).mp h
    refine ⟨(φ c)⁻¹ • X.map φ,(φ c)⁻¹ • Y.map φ,?_⟩
    rw [Matrix.mul_smul,Matrix.smul_mul,←smul_add,he,inv_smul_smul₀ (show φ c ≠ 0 from hc)]
  rintro ⟨U,V,h⟩
  obtain ⟨c,hc,X,Y,he⟩ := clear_factors φ A B D h
  exact ⟨c,hc,X,Y,(specialize_identity φ A B D c X Y).mpr he⟩
end LinearCertificate
end
end ZilberPink.Coordinates
