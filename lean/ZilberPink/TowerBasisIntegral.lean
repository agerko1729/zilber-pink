import ZilberPink.TowerBasisTower
import ZilberPink.MixedCuspTower
import ZilberPink.EAIntegralSpan

/-!
# Integral vectors in a simultaneously adapted basis

The vectors give a complex basis. Unimodularity in the ambient
integral lattice is unnecessary.
-/

namespace ZilberPink.Coordinates

open Matrix Module Set WeightEstimate WeightDescent Filtered

variable {r k : ℕ} {N : Fin k → Mat r}

theorem WeightEstimate.Chains.level_aut {M : Mat r} (D : Chains M) (σ : ℂ ≃+* ℂ) (h : σ.mapMatrix M = M)
    {j : ℤ} {v : Vec r} (hv : v ∈ D.level j) : σ ∘ v ∈ D.level j := by
  have he : σ.mapMatrix (D.cutoff j) = D.cutoff j := D.graded_fixed h fun _ => by split <;> simp
  change (D.cutoff j).mulVec v = 0 at hv
  change (D.cutoff j).mulVec (σ ∘ v) = 0
  funext i
  have ha := σ.toRingHom.map_mulVec (D.cutoff j) v i
  change σ ((D.cutoff j).mulVec v i) = (σ.mapMatrix (D.cutoff j)).mulVec (σ ∘ v) i at ha
  rw [he,hv,Pi.zero_apply,map_zero] at ha
  exact ha.symm

namespace JointCusp.FaceSystem

variable (D : FaceSystem N) {T : List (Finset (Fin k))}

theorem intersection_aut (hn : Logs N) (a : Finset (Fin k) → ℤ) (σ : ℂ ≃+* ℂ) (v : Vec r) (hv : v ∈ D.intersection T a) :
    σ ∘ v ∈ D.intersection T a := by
  rw [mem_intersection] at hv ⊢
  exact fun J hJ => (D.chains J).level_aut σ (hn.rational_ray _ σ) (hv J hJ)

theorem intersection_integral (hn : Logs N) (a : Finset (Fin k) → ℤ) :
    D.intersection T a ≤ Submodule.span ℂ {v ∈ D.intersection T a | Integral v} := by
  apply le_of_integralPoints_le (D.intersection_aut hn a)
  intro v hv
  exact Submodule.subset_span ⟨hv,fun i => ⟨v i,rfl⟩⟩

theorem exists_integral_adapted (hn : Logs N) (ht : T.Pairwise (· ⊆ ·)) :
    ∃ (b : Basis (Fin r) ℂ (Vec r)) (m : Fin r → Finset (Fin k) → ℤ), D.Adapted T b m ∧ ∀ i, Integral (b i) := by
  obtain ⟨b,m,hb⟩ := D.exists_adapted ht
  let S := fun i => {v ∈ D.intersection T (m i) | Integral v}
  have hs (i) : b i ∈ Submodule.span ℂ (S i) :=
    D.intersection_integral hn _ ((D.mem_intersection ..).mpr fun I hI => (hb I hI).column i)
  obtain ⟨c,hc⟩ := select_basis b S hs
  refine ⟨c,m,fun I hI => (hb I hI).change (D.chains I).level_mono ?_,fun i => (hc i).2⟩
  exact fun i => (D.mem_intersection ..).mp (hc i).1 I hI

end JointCusp.FaceSystem
end ZilberPink.Coordinates
