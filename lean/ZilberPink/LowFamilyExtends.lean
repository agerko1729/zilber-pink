import ZilberPink.TotalFamilyExistence
import ZilberPink.GaugeFamilyArithmetic

/-!
# An integral VHS on a neighborhood with specified punctures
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

open GaugeFamily
variable [Fintype S] (H : HodgeChart C W Q B v e V x N S)

variable {k : ℕ} {u' : Vec k} {f : Vec k → Vec n} {L : Vec k → Finset ℂ}

/-- The total Hodge atlas, common integral lattice and central
comparison on an open neighborhood in specified coordinates. -/
def ExtendsLocally (V : Variation (AffineLine.model P) r) (x : punctured P)
    (L : Vec k → Finset ℂ) (u : Vec k) :=
  ∃ (O : Set (Vec k)) (A : BoundaryFamily.Data (Vec k) r) (F : Vec k × ℂ → Mat r)
    (R : Realization V (A.coeff u)), u ∈ O ∧ Center A u F x R ∧ (∀ y ∈ O, A.D y = punctured (L y)) ∧
      TotalFamily.Atlas A F V.weight V.label (form V x) (RealizedFamily.group V x) O

theorem HodgeChart.extends_locally (hf : AnalyticAt ℂ f u') (he : f u' = 0)
    (hh : ∀ᶠ y in 𝓝 u', BettiLevel S C W Q e V N (f y) ∧ H.deleted (f y) = L y)
    (hv : TotalFamily.NoHighFixed V.endomorphisms (AffineLine.of x.val x.property)) :
    ExtendsLocally V x L u' := by
  obtain ⟨O,hO,_,_,hA⟩ := H.total_leaf hf he (hh.mono fun _ h => h.1) hv
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp (inter_mem (hA.opened.mem_nhds hO) (hh.mono fun _ h => h.2))
  obtain ⟨R,hR,ha⟩ := H.realized
  let A := family C W v x.val N
  let F := flags C B
  have hc : Center A 0 F x R := ⟨congrArg punctured H.central,rfl,hR.symm,ha⟩
  obtain ⟨R',hc'⟩ := hc.reparam he
  refine ⟨U,A.reparam f,reparam f F,R',hu,hc',fun _ h => congrArg punctured (hU h).2,?_⟩
  exact ⟨ho,fun _ h => hA.connected _ (hU h).1,fun _ h => hA.fiber _ (hU h).1,
    hA.integral,hA.isometry,fun _ h => hA.polar _ (hU h).1,fun _ h => hA.horizontal _ (hU h).1⟩

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
