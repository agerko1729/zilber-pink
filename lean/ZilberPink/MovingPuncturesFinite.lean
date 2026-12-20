import ZilberPink.MovingPuncturesReturn
import ZilberPink.IntegralCentersPoles
import ZilberPink.ConjugateClosureFinite

/-!
# Conjugating an integral system with finite monodromy preserves integrality for moving poles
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

open ConjugateReturn
variable {P' : Finset ℂ} {y : punctured P'} {A : ℂ → Mat r} (U : Realization V A)

theorem finite_closure_eq (hv : (group V x : Set (RationalChange r)).Finite) :
    V.algebraicMonodromy (AffineLine.of x.val x.property) = RationalChange.l '' (group V x : Set (RationalChange r)) := by
  let H := RationalChange.l '' (group V x : Set (RationalChange r))
  have hd : ∀ X ∈ H, X.det ≠ 0 := by rintro _ ⟨u,_,rfl⟩; exact u.det_left_ne_zero
  have hh : (id '' H).Finite := (hv.image _).image _
  have he := image_frameClosure_of_finite hd (F:=id) FrameRegular.entry hh
  rw [image_id,image_id] at he
  exact he

theorem integral_of_finite_moving (hv : (group V x : Set (RationalChange r)).Finite)
    (ha : LogarithmicEnds P A) (σ : ArithmeticAut) (hQ : P.image σ ⊆ P') (hy : σ x.val = y.val)
    (hb : AnalyticOnNhd ℂ (conjugate σ A) (punctured P')) :
    IntegralSystem P' (conjugate σ A) y.val (σ.toRingHom.mapMatrix (ConjugateReturn.initial x U)) := by
  obtain ⟨S,_,hs⟩ := exists_generating_loops _ y
  have hh : Returns (punctured P') (conjugate σ A) y.val (σ.toRingHom.mapMatrix (ConjugateReturn.initial x U)) (group V x) := by
    apply returns_of_generates hb hs (initial_map_det x U σ)
    intro γ _
    have ht := moving_mem_monodromy x U σ ha hQ hy hb γ
    change _ ∈ V.algebraicMonodromy (AffineLine.of x.val x.property) at ht
    rw [finite_closure_eq hv] at ht
    obtain ⟨g,hg,he⟩ := ht
    exact ⟨g,hg,he.symm⟩
  intro T hT
  obtain ⟨g,hg,he⟩ := hh _ hT
  exact ⟨g,group_integral V x _ hg,he⟩


end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
