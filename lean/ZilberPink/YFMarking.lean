import ZilberPink.YHInfimum
import ZilberPink.MNRepresentation
import ZilberPink.RepresentationTrace

/-!
# Character invariance of the energy in a fixed conformal chart
-/

namespace ZilberPink.Energy.Hermitian

open Matrix Arithmetic Set
open scoped Matrix.Norms.Elementwise ComplexOrder

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ τ : F →* Mat r}

theorem intertwines_of_character [(matrixRep ρ).IsSemisimpleRepresentation]
    [(matrixRep τ).IsSemisimpleRepresentation] (h : ∀ a, (ρ a).trace = (τ a).trace) :
    ∃ A : Mat r, IsUnit A.det ∧ ∀ a, A * ρ a = τ a * A := by
  obtain ⟨e, he⟩ := exists_intertwiner_of_trace (matrixRep ρ) (matrixRep τ)
    (fun u => (Matrix.trace_toLin'_eq _).trans ((h u).trans (Matrix.trace_toLin'_eq _).symm))
  let T := LinearMap.toMatrix' e.toLinearMap
  have heq (v : Vec r) : T.mulVec v = e v := LinearMap.toMatrix'_mulVec _ v
  have hi : Function.Injective T.mulVec := fun _ _ huv => e.injective (by simpa only [heq] using huv)
  refine ⟨T, (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hi), fun a => ?_⟩
  apply Matrix.toLinAlgEquiv'.injective
  rw [map_mul, map_mul]
  apply LinearMap.ext
  intro x
  change T.mulVec ((ρ a).mulVec x) = (τ a).mulVec (T.mulVec x)
  rw [heq, heq]
  exact he a x

variable (M : FlatMetric X τ) (A : Mat r) (ha : IsUnit A.det) (h : ∀ a, A * ρ a = τ a * A)

noncomputable def FlatMetric.change : FlatMetric X ρ where
  value := pull A ∘ M.value
  pos p := (M.pos p).conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr ha))
  localForm p := pull A ∘ M.localForm p
  smooth p := (pull A).contDiff.contDiffAt.comp _ (M.smooth p)
  agrees p := (M.agrees p).mono fun _ he => congrArg (pull A) he
  equivariant a p := by
    change pull A (M.value (X.deck a p)) = pull (ρ a) (pull A (M.value p))
    rw [M.equivariant, ← pull_apply, pull_mul, pull_mul, h]

theorem FlatMetric.change_density : (M.change A ha h).baseDensity = M.baseDensity := by
  funext z
  by_cases hp : ∃ p, X.z p = z
  · obtain ⟨p, rfl⟩ := hp
    rw [FlatMetric.baseDensity_eq, FlatMetric.baseDensity_eq]
    exact density_pull ha (M.local_pos p) ((M.smooth p).differentiableAt one_ne_zero)
  simp only [FlatMetric.baseDensity, dif_neg hp]

theorem densities_eq [(matrixRep ρ).IsSemisimpleRepresentation]
    [(matrixRep τ).IsSemisimpleRepresentation] (he : ∀ a, (ρ a).trace = (τ a).trace) :
    range (FlatMetric.baseDensity (X := X) (ρ := ρ)) = range (FlatMetric.baseDensity (X := X) (ρ := τ)) := by
  obtain ⟨B, hb, hf⟩ := intertwines_of_character he
  obtain ⟨C, hc, hg⟩ := intertwines_of_character (fun a => (he a).symm)
  apply Subset.antisymm
  · rintro _ ⟨N, rfl⟩
    exact ⟨N.change C hc hg, N.change_density C hc hg⟩
  rintro _ ⟨N, rfl⟩
  exact ⟨N.change B hb hf, N.change_density B hb hf⟩

end ZilberPink.Energy.Hermitian
