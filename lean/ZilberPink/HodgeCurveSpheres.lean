import ZilberPink.HodgeCurveUncountable
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Meeting each sufficiently small sphere suffices on a parameter curve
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

namespace Exceptional

variable {y : Vec (h+r*r)} {z : ℂ}

open ProjectionPatches
variable {s : Fin l → Fin q} {w : Vec q} {O : Set (Vec q)}

/-- This is the topological conclusion required from a curve
approximation argument. A single accumulating sequence need
not give it. -/
def MeetsSpheres (A : Set (Vec q)) (w : Vec q) :=
  ∃ R > (0:ℝ), ∀ r ∈ Ioo 0 R, ∃ y ∈ A, dist y w = r

theorem MeetsSpheres.uncountable {A : Set (Vec q)} (h : MeetsSpheres A w) : UncountableGerm A w := by
  obtain ⟨R,hR,h⟩ := h
  intro T hT hc
  obtain ⟨r,hr,ht⟩ := Metric.mem_nhds_iff.mp hT
  have hd := (hc.image (fun y => dist y w)).dense_compl ℝ
  have hm : (Ioo 0 (min R r)).Nonempty := nonempty_Ioo.mpr (lt_min hR hr)
  obtain ⟨a,ha,hb⟩ := hd.exists_mem_open isOpen_Ioo hm
  obtain ⟨z,hz,he⟩ := h a ⟨hb.1,hb.2.trans_le (min_le_left _ _)⟩
  have hT : z ∈ T := ht (Metric.mem_ball.mpr (he.trans_lt (hb.2.trans_le (min_le_right _ _))))
  exact ha ⟨z,⟨hT,hz⟩,he⟩

theorem separated_of_spheres (hx : IsAlgebraic ℚ x.val) (hs : S.Finite) (ho : IsOpen O)
    (D : Specialization.Chart w 1) (h : MeetsSpheres (markedLocus V x S s w O) w) :
    ∃ᶠ y in 𝓝 w, y ∈ markedLocus V x S s w O ∧
      Separation.SeparatedOn (parameterClosure w) y ∧ ∃ σ : ArithmeticAut, σ ∘ w = y :=
  (separated_on_curve hx hs ho D h.uncountable).2

end Exceptional

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
