import ZilberPink.MeridianOrbitFamily
import ZilberPink.AdjointMeridianResidue

/-! A rank test on a normalized analytic realization of the moving connection. -/

namespace ZilberPink.MeridianOrbit

open Set Filter Function Arithmetic Trace Energy Energy.Characters
open scoped Topology
noncomputable section

variable {r : ℕ} {X Y Z : Plane}

open Coordinates AffineLine ClosedFamily RiemannCover.Inertia GroupRigidity
open Fuchsian Fuchsian.Infinitesimal Fuchsian.Physical PlaneVariation LogDegree PlaneFlag

variable {P : Finset ℂ} {x : Space P} {V : Variation (model P) r}
    (D : V.MonodromySplit (smooth P) x) {n : ℕ} (b : MeridianCircuit (planePoint x) n)

theorem codim_of_residues {A : ℂ → Mat D.s} (C : Realization D.moving.variation A)
    {d : Fin D.s → ℤ} {N : PolMat D.s}
    (h : NormalSplit P A d) (ha : Clears P 1 N A) (hn : Profile d (P.card-1) N)
    (hr : ∑ q, (Physical.residues P d N q).rank ≤ 2*D.s) :
    ∑ j, lieCodim V x (V.loopMatrices (classicalLine P) (planePoint x) (b.loop j)) ≤
      2 * V.monodromyDimension x := by
  classical
  choose p he using pole_of_circuit b
  have hi : Injective p := fun i j hij => b.distinct (by rw [←he,←he,hij])
  have hu (i : Fin n) : b.loop i = planeLoops x (circuitLoop b i) :=
    ((MulEquiv.ofBijective (planeLoops x) (planeLoops_bijective x)).apply_symm_apply _).symm
  calc
    _ = ∑ i, (D.moving.variation.loopMatrices (classicalLine P) (planePoint x) (b.loop i)-1).rank := by
      simp only [hu,planeLoops_matrix,lieCodim_piMatrices D]
    _ ≤ ∑ i, (Physical.residues P d N (p i)).rank := Finset.sum_le_sum fun i _ =>
      rank_meridian_le_residue C h ha hn ((he i).symm ▸ b.meridian i)
    _ = ∑ q ∈ Finset.univ.image p, (Physical.residues P d N q).rank := by
      rw [Finset.sum_image hi.injOn]
    _ ≤ ∑ q, (Physical.residues P d N q).rank := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ _ := by rwa [←D.rank_eq]

end
end ZilberPink.MeridianOrbit
