import ZilberPink.PunctureAlignScott
import ZilberPink.MeridianOrbitResidue

/-!
# Realization under a centralizer bound in the original Lie algebra
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}

open FrameTuple FreeCoordinates
variable {h n q : ℕ} {p : Vec (h+r*r)} {C : Specialization.Chart p n}
    {w : Vec h → Space d l} {v : Vec h → Fin l → ℂ} {x : punctured P}

namespace Filtered

open ArithmeticKernel
local notation "k₀" => algebraicClosure ℚ ℂ
variable {a : Fin r → ℤ} {u : ℤ} {e : ℕ}

open BoundaryFamily RealizedFamily
variable {W : Slots d l → Ring h} {Q B : FamilyMatrix h r} {N : Mat r}
    {V : Variation (AffineLine.model P) r} {S : Set (Path x x)} {t : Vec n}

open AffineLine RiemannCover.Inertia Physical ScottMotion Energy.Characters LowerDimension

open GroupRigidity

theorem realization_of_lieCodim {z : AffineLine.Space P} (V : Variation (model P) r)
    (hx : IsAlgebraic ℚ (planePoint z).val) {n : ℕ} (b : MeridianCircuit (planePoint z) n)
    (hr : ∑ i, lieCodim V z (V.loopMatrices (classicalLine P) (planePoint z) (b.loop i)) ≤
      2 * V.monodromyDimension z) :
    Nonempty (V.MovingLoopRealization (smooth P)) := by
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth (smooth P) z
  have he (i : Fin n) : b.loop i = planeLoops z (circuitLoop b i) :=
    ((MulEquiv.ofBijective (planeLoops z) (planeLoops_bijective z)).apply_symm_apply _).symm
  have ht : ∑ i, (D.moving.variation.loopMatrices (classicalLine P) (planePoint z) (b.loop i)-1).rank ≤ 2*D.s := by
    simpa only [he,planeLoops_matrix,lieCodim_piMatrices D,D.rank_eq] using hr
  exact realization_of_group b hx D ht

theorem realization_of_residues {z : AffineLine.Space P} (D : V.MonodromySplit (smooth P) z)
    (hx : IsAlgebraic ℚ (planePoint z).val) {A : ℂ → Mat D.s} {d : Fin D.s → ℤ} {N : PolMat D.s}
    (R : Realization D.moving.variation A) (hn : NormalSplit P A d) (hc : Clears P 1 N A)
    (hp : Profile d (P.card-1) N) (hr : ∑ q, (Physical.residues P d N q).rank ≤ 2*D.s) :
    Nonempty (V.MovingLoopRealization (smooth P)) := by
  obtain ⟨b⟩ := Scott.exists_meridianCircuit (planePoint z)
  exact realization_of_lieCodim V hx b (MeridianOrbit.codim_of_residues D b R hn hc hp hr)


end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
