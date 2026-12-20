import ZilberPink.RegularSingularConjugate

/-! The normalized residue at a moving pole is obtained by applying the coefficient automorphism. -/

namespace ZilberPink.ScottMotion

open Set Filter Function Matrix Coordinates Fuchsian
open PlaneVariation PlaneFlag Infinitesimal AffineLine PathCover
open RiemannCover.Inertia Physical ConjugateReturn LogDegree MeridianLimit
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {A : ℂ → Mat r} {d : Fin r → ℤ} {N : PolMat r}

open FilteredLine

variable (σ : ArithmeticAut)

def pole (q : Pole P) : Pole (P.image σ) :=
  q.map fun p => ⟨σ p.val,Finset.mem_image_of_mem _ p.property⟩

theorem place_pole (q : Pole P) : place (pole σ q) = (place q).map σ := by cases q <;> rfl

theorem circle_pole (q : Pole P) : circle (pole σ q) = circle q := by cases q <;> rfl

theorem poles_image (P : Finset ℂ) (z : ℂ) : poles (P.image σ) (σ z) = σ (poles P z) := by
  unfold poles
  rw [Finset.prod_image σ.injective.injOn,map_prod]
  exact Finset.prod_congr rfl fun p _ => (map_sub σ z p).symm

theorem clears_image (ha : Clears P 1 N A) : Clears (P.image σ) 1 (mapPol σ N) (conjugate σ A) := by
  intro z hz
  obtain ⟨t,rfl⟩ := σ.surjective z
  have ht : t ∉ P := fun h => hz (Finset.mem_image_of_mem _ h)
  rw [eval_mapPol,conjugate_apply,conjugate_apply,ha t ht,pow_one,pow_one,poles_image]
  exact Matrix.ext fun i j => map_mul σ _ _

theorem profile_image (h : Profile d (P.card-1) N) : Profile d ((P.image σ).card-1) (mapPol σ N) := by
  rw [Finset.card_image_of_injective _ σ.injective]
  exact profile_map h σ

theorem factor_image (q : Pole P) : factor (pole σ q) = σ (factor q) := by
  cases q with
  | none => change (-1:ℂ) = σ (-1);simp
  | some z =>
    change (poles ((P.image σ).erase (σ z.val)) (σ z.val))⁻¹ = σ (poles (P.erase z.val) z.val)⁻¹
    rw [←Finset.image_erase σ.injective,poles_image,map_inv₀]

theorem residues_image (q : Pole P) :
    Physical.residues (P.image σ) d (mapPol σ N) (pole σ q) = (Physical.residues P d N q).map σ := by
  cases q with
  | some z =>
    change evaluate (mapPol σ N) (σ z.val) = (evaluate N z.val).map σ
    rw [eval_mapPol,conjugate_apply]
    rfl
  | none =>
    change top d ((P.image σ).card-1) (mapPol σ N) - indices d = (top d (P.card-1) N - indices d).map σ
    rw [Finset.card_image_of_injective _ σ.injective]
    ext i j
    change ((N i j).map σ.toRingHom).coeff _ - indices d i j = σ ((N i j).coeff _ - indices d i j)
    rw [map_sub,Polynomial.coeff_map]
    simp only [indices,diagonal_apply]
    split_ifs <;> simp

theorem residue_image (q : Pole P) :
    factor (pole σ q) • Physical.residues (P.image σ) d (mapPol σ N) (pole σ q) =
      (factor q • Physical.residues P d N q).map σ := by
  rw [factor_image,residues_image]
  exact Matrix.ext fun i j => (map_mul σ _ _).symm

end
end ZilberPink.ScottMotion
