import ZilberPink.EllipticMotionBranches
import ZilberPink.EllipticMotionUpper
import ZilberPink.EllipticMotionChange
import ZilberPink.ModularDescentRankTwo

/-!
# The conjugate trace test in rank two and positive period dimension
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates Fuchsian OrbitDescent.Jet Matrix AffineLine ModularDescent FilteredLine.LineJet
open scoped MatrixGroups Matrix.Norms.Frobenius
namespace EllipticMotion
variable {P : Finset ℂ} (U : UpperCharts (model P)) {x : ℂ}

open Fuchsian.Infinitesimal Fuchsian.Infinitesimal.Equations.Filtered

theorem upper (hn : ¬ ∃ c, ∀ z, U.jValue z = c) (a : PathCover.punctured P) : OmitsDisks U.variation a := by
  obtain ⟨A,C,_,ha,hC⟩ := U.variation.exists_regular_realization
  obtain ⟨x,p,q,⟨H⟩⟩ := exists_relative U (C:=C) hC hn
  exact H.omitsDisks C ha x.property a

theorem elliptic {V : Variation (model P) 2} (he : V.IsElliptic)
    (hn : 0 < V.data.p (whole (Space P))) (a : PathCover.punctured P) : OmitsDisks V a := by
  obtain ⟨z⟩ := (inferInstance : Nonempty (Space P))
  obtain ⟨s,hs⟩ := he.2
  obtain ⟨D,_,hD⟩ := UpperCharts.exists_positive_lattice V he.1 z
  let W := D.variation (smooth P)
  have hq (i) : W.Q i = D.e.pushPairing D.Q := rfl
  let U := UpperCharts.fromOriented W he.1 s hs hq hD
  have hl : U.variation.LocalHodgeQuotient W := by
    refine ⟨he.1.symm,fun x => ⟨x,x,MTQuotient.identity 2,?_⟩⟩
    refine (W.openPatch _ _ (W.covers x)).mono fun y hy => ⟨hy,hy,fun t _ => ?_⟩
    change 1 * torusOperator 1 U.variation.label (U.variation.H x y) t =
      torusOperator 1 W.label (W.H x y) t * 1
    rw [one_mul,mul_one]
    exact torusOperator_eq_of_pieces_eq _ _ _ _ _ (U.variation.polarized x y hy).basis
      (W.polarized x y hy).basis (fun p => (UpperCharts.fromOriented_pieces W he.1 s hs hq hD hy p).symm) t
  have hv := hl.representation.period_le (smooth P) (whole (Space P))
  rw [show W.data = V.data from D.data_eq _] at hv
  exact of_remarking D (of_same (upper U (nonconstant (hn.trans_le hv)) a) rfl)

theorem positive {V : Variation (model P) 2} (hn : 0 < V.data.p (whole (Space P)))
    (a : PathCover.punctured P) : OmitsDisks V a := by
  obtain ⟨n,h⟩ := V.elliptic_shift hn
  exact of_same (elliptic h (hn.trans_le (V.period_le_shift n _)) a) rfl
end EllipticMotion
end
end ZilberPink.Legendre
