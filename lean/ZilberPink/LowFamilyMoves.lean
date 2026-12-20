import ZilberPink.LowFamilyRank
import ZilberPink.LowFamilyBall
import ZilberPink.LowFamilyInterior
import ZilberPink.HodgePatchesPropagation

/-!
# Local transport and propagation across a parameter ball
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

variable {k : ℕ} (D : ParameterBall k q) {b : Vec k}

theorem carries_on_ball (hx : IsAlgebraic ℚ x.val) (hs : S.Finite)
    (hb : b ∈ D.U) (hv : Carries V x S (deleted s (D.g b))) (hn : D.g b ∉ lowTuples q k) :
    ∀ᶠ t in 𝓝 b, Carries V x S (deleted s (D.g t)) := by
  obtain ⟨j,⟨E⟩⟩ := Specialization.exists_chart (D.g b)
  obtain ⟨hle,he⟩ := D.compares hb E
  have hw : D.g b ∈ markedLocus V x S s (D.g b) univ := ⟨mem_univ _,fun _ _ h => h,hv⟩
  have hm := marked_open hx hs isOpen_univ hw hn E hle
  filter_upwards [(D.analytic b hb).continuousAt.eventually hm,he (relation_dimension_ge hx hn E V)] with t hm he
  exact (hm he).2.2

def ballLocus (D : ParameterBall k q) (V : Variation (AffineLine.model P) r) (x : punctured P)
    (S : Set (Path x x)) (s : Fin l → Fin q) :=
  {b ∈ D.U | Carries V x S (deleted s (D.g b))}

/-- A closed transported locus with one interior point fills
the parameter ball. No arithmetic descent is used. -/
theorem fills_ball (hx : IsAlgebraic ℚ x.val) (hs : S.Finite)
    (hc : D.U ∩ closure (ballLocus D V x S s) ⊆ ballLocus D V x S s)
    (hi : (interior (ballLocus D V x S s)).Nonempty) :
    ∀ t ∈ D.U, Carries V x S (deleted s (D.g t)) := by
  have h := D.small (small_lowTuples k)
  obtain ⟨b,hb⟩ := hi
  have hf : D.U ⊆ ballLocus D V x S s := by
    apply h.fills D.openU D.convex hc _ ⟨b,(interior_subset hb).1,hb⟩
    intro t ht hv hn
    exact inter_mem (D.openU.mem_nhds ht) (carries_on_ball D hx hs ht hv.2 (fun h => hn ⟨ht,h⟩))
  exact fun t ht => (hf ht).2

end Exceptional

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
