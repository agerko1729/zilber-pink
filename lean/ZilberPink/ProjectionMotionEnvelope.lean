import ZilberPink.ProjectionMotionIntegral
import ZilberPink.IsolationTransferExceptional

/-!
# A single nonexceptional model of the coefficient values gives integral competitors
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Energy.Characters AffineLine TubeModel

open Fuchsian.Infinitesimal.Equations Fuchsian.Infinitesimal.Equations.Filtered.Exceptional
open LowerDimension
namespace TubeModel

variable {k n l q d : ℕ} {P : Finset ℂ} {w : ℂ} (D : Envelope P w)

open PathCover Fuchsian Fuchsian.Infinitesimal Equations.Filtered

open LogDegree FrameTuple ArithmeticKernel
variable {h r : ℕ} {a : Fin r → ℤ} {W : Slots a l → Ring h}
    {s : Fin l → Fin h} {V : Variation (model P) r} {x : punctured P} {p : Vec (h+r*r)}

theorem realizesNearby_of_nonexceptional (hp : BasedPresentation W (fun y => y ∘ s) V x p)
    (hx : IsAlgebraic ℚ x.val) {K : Finset ℂ} (hk : ∀ i, base h r p i ∈ K) (hK : ¬ AlwaysExceptional K) :
    RealizesNearby W s x.val p := by
  unfold AlwaysExceptional at hK
  push Not at hK
  obtain ⟨w,_,D,hD⟩ := hK
  obtain ⟨E,hE,_,_⟩ := Configuration.model_patch D.ht D.T.smooth.2 D.hj (P:=fun z => (D.F.X z).P) D.hp
    (D.T.M.value D.b)
  have he : Finset.univ.image (E.D.g E.b ∘ D.s) = K := by rw [hE];exact (D.poleTuple_image D.b).trans D.center
  have hf (i : Fin h) : ∃ j, E.D.g E.b j = base h r p i := by
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (he.symm ▸ hk i)
    exact ⟨D.s j,hj⟩
  choose π hπ using hf
  obtain ⟨d,Y,Z,T,e,b,L,N,n,C,S,hS,H⟩ := exists_hodge_chart V x hx (E.D.g E.b)
  letI := hS
  obtain ⟨m,⟨A⟩⟩ := Specialization.exists_chart (E.D.g E.b)
  apply realizesNearby_of_rank H hp π (funext hπ) A
  apply (E.D.compares E.member A).1.trans
  apply project_rank_ge H hx
  rw [hE];exact hD

end TubeModel
end
end ZilberPink.Coordinates
