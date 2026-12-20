import ZilberPink.FirstMonodromyPreserve
import ZilberPink.RealizedFamilySystem
import ZilberPink.FirstMonodromyBetti
import ZilberPink.BoundaryFamilyGram

/-!
# Moving generators transfer the integral local system
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace RealizedFamily

open PathCover AffineLine Infinitesimal BoundaryFamily Matrix
variable {P : Finset ℂ} {r : ℕ} {A : ℂ → Mat r} {L : Mat r} {x : punctured P}
    {Γ : Subgroup (RationalChange r)} {Q : Matrix (Fin r) (Fin r) ℚ}
    {a : Fin r → ℤ} {w : ℤ} {B : ℂ → Mat r}

variable {V : Variation (model P) r} {P' : Finset ℂ} {S : Set (Path x x)}

def group (V : Variation (model P) r) (x : punctured P) := V.monodromyGroup (of x.val x.property)

theorem group_integral (V : Variation (model P) r) (x : punctured P) : ∀ e ∈ group V x, e.integral := by
  rintro _ ⟨γ,rfl⟩
  exact V.transportChange_integral γ

theorem group_isometry (V : Variation (model P) r) (x : punctured P) :
    group V x ≤ PeriodSymmetry.isometries (V.Q (of x.val x.property)) := by
  rintro _ ⟨γ,rfl⟩
  exact V.transportChange_isometry γ

theorem group_loop (V : Variation (model P) r) (γ : Path x x) :
    ∃ e ∈ group V x, V.loopMatrices (classicalLine P) x (.fromPath (.mk γ)) = e.l :=
  ⟨V.transportChange (γ.map (classicalLine P).continuous),⟨_,rfl⟩,rfl⟩

def Matches (V : Variation (model P) r) (x : punctured P) (S : Set (Path x x)) (A : ℂ → Mat r) (L : Mat r) :=
  ∀ γ ∈ S, returnMatrix A γ L = V.loopMatrices (classicalLine P) x (.fromPath (.mk γ))

theorem Matches.returns (h : Matches V x S A L) (hS : MovingTests P' x S)
    (hA : AnalyticOnNhd ℂ A (punctured P')) (hL : L.det ≠ 0) :
    Returns (punctured P') A x.val L (group V x) := by
  obtain ⟨v,f,he,hg,hf⟩ := hS
  rw [← he]
  apply returns_of_generates hA hg hL
  rintro _ ⟨γ,hγ,rfl⟩
  obtain ⟨e,he,he'⟩ := group_loop V γ
  refine ⟨e,he,?_⟩
  have hk := congrFun (framedReturn_eq_of_path (hf γ hγ) (fun t : ℂ × ℂ => A t.2) (fun _ => L)) 0
  exact hk.trans ((h γ hγ).trans he')

end RealizedFamily
end
end ZilberPink.Fuchsian
