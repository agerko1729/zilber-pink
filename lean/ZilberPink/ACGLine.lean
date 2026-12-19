import ZilberPink.ACGEvaluation
import ZilberPink.ABLLocus
import ZilberPink.HodgeBases

/-!
# The two tests on a rational tensor line

On the dyadic side membership in the stabilizer is
defined by its rational equations. Comparison with
the complex action is independent of the embedding.
-/

namespace ZilberPink.Coordinates.Tensor.LineDetector

open Set DyadicOrbit.MatrixRows
noncomputable section

variable {r : ℕ} {G : Set (Mat r)} (D : LineDetector G) {w : ℤ} {a : Fin r → ℤ}
    {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}

def IsHodge (w : ℤ) (a : Fin r → ℤ) (B : Mat r) : Prop :=
  ∃ p, D.v ∈ hodgeVectors w a B D.m D.k p

include D in
theorem rational : RationalGroup G := by
  have he : G = {T | T.det ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ (rho D.m D.k T).mulVec D.v = c • D.v} :=
    Set.ext D.detects
  have h := rational_common_scalar (fun _ : Fin 1 => D.v) (fun _ => D.integral)
  simpa only [forall_const,← he] using h

theorem isHodge_iff (hB : Polarized w a Q B) : D.IsHodge w a B ↔ pointGroup w a B ⊆ G := by
  constructor
  · rintro ⟨p,hp⟩ T hT
    obtain ⟨c,hc,he⟩ := common_scalar_of_hodgeVectors hB.basis (fun _ : Fin 1 => hp) T hT
    obtain ⟨E,heq⟩ := (rational_pointGroup w a B hB.basis).equations
    rw [heq] at hT
    exact (D.detects T).mpr ⟨hT.1,c,hc,he 0⟩
  intro h
  have ht := (torus_le_pointGroup w a B).trans h
  obtain ⟨p,hp⟩ := D.exists_homogeneousWeight hB.basis ht
  exact ⟨p,D.integral,D.balanced_of_torus hB ht,hp⟩

variable {Γ : Type} [Group Γ] (τ : Γ →* Matrix (Fin r) (Fin r) ℤ_[2])

def IsStable (_D : LineDetector G) : Prop :=
  ∀ g, (τ g).map (algebraMap ℤ_[2] ℚ_[2]) ∈ RationalLocus.points ℚ_[2] G

theorem isStable_iff (f : ℚ_[2] →+* ℂ) : D.IsStable τ ↔ range (inComplex τ f) ⊆ G := by
  have hp (T : Matrix (Fin r) (Fin r) ℚ_[2]) :
      T ∈ RationalLocus.points ℚ_[2] G ↔ T.map f ∈ RationalLocus.points ℂ G := by
    have hd : (T.map f).det ≠ 0 ↔ T.det ≠ 0 := by
      change (f.mapMatrix T).det ≠ 0 ↔ _
      rw [← RingHom.map_det,map_ne_zero]
    have he (p : MvPolynomial (Fin r × Fin r) ℚ) :
        f (MvPolynomial.eval₂ (algebraMap ℚ ℚ_[2]) (coordinates T) p) =
        MvPolynomial.eval₂ (algebraMap ℚ ℂ) (coordinates (T.map f)) p := by
      rw [MvPolynomial.eval₂_comp_left,show f.comp (algebraMap ℚ ℚ_[2]) = algebraMap ℚ ℂ from Subsingleton.elim _ _]
      rfl
    simp only [RationalLocus.points,mem_setOf_eq,hd,← he,map_eq_zero]
  rw [RationalLocus.complex_points G D.rational] at hp
  constructor
  · rintro h _ ⟨g,rfl⟩
    exact (hp _).mp (h g)
  intro h g
  exact (hp _).mpr (h (mem_range_self g))

end
end ZilberPink.Coordinates.Tensor.LineDetector
