import ZilberPink.GaugeFamilyReturn
import ZilberPink.BoundaryFamilyGram

/-!
# Horizontal forms are invariant under every tested return
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

open PathCover BoundaryFamily Matrix
variable {P D : Finset ℂ} {x : punctured P} {S : Set (Path x x)} {L : Mat r}

theorem MovingTests.isometry (hs : MovingTests D x S)
    (ha : AnalyticOnNhd ℂ A (punctured D)) (hL : L.det ≠ 0) (hF : Horizontal D A (FlatForm.dual A) F)
    (γ : Path x x) (hγ : γ ∈ S) :
    let U := L.transpose * F x.val * L
    let T := returnMatrix A γ L
    T.transpose*U*T = U := by
  obtain ⟨v,f,hx,_,hf⟩ := hs
  let T := returnMatrix A γ L
  have h₀ : returnMatrix A (f γ) L = T :=
    congrFun (framedReturn_eq_of_path (hf γ hγ) (fun t : ℂ × ℂ => A t.2) (fun _ => L)) 0
  have he : L*T = (linearTable ha).transport.move (f γ) L := by
    rw [← h₀,returnMatrix_eq_transport ha,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hL)]
  have hg := Reach.gram D.finite_toSet.isClosed.isOpen_compl ha hL hF (reach_move ha (f γ) L)
  rw [← he,hx,transpose_mul] at hg
  simpa only [mul_assoc] using hg

end Infinitesimal
end
end ZilberPink.Fuchsian
