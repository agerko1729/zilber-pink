import ZilberPink.GaugeFamilySeparated
import ZilberPink.GaugeFamilyOpen

/-!
# Full projected rank supplies both algebraic parameters and separated conjugates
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

variable {k : ℕ} {f : Vec h → Vec q}

def HodgeChart.rank (_H : HodgeChart C W Q B v e V x N S) (f : Vec h → Vec q) :=
  projectedRank (returnsAndForm S C W Q e) (f ∘ source C)

/-- A local section on the entire parameter locus. Its values
support polarized integral variations in the indicated marking. -/
theorem HodgeChart.full_projection (D : Specialization.Chart (f (source C 0)) k)
    (hf : ∀ i, RegularOverAlgebraics C.g (fun t => f (source C t) i)) (hr : k ≤ H.rank f) :
    ∃ L : Vec q → Vec n, AnalyticAt ℂ L (f (source C 0)) ∧ L (f (source C 0)) = 0 ∧
      ∀ᶠ z in 𝓝 (f (source C 0)), z ∈ parameterClosure (f (source C 0)) →
        BettiLevel S C W Q e V N (L z) ∧ H.supports (L z) ∧ f (source C (L z)) = z := by
  obtain ⟨L,ha,h₀,hh⟩ := (H.separation.1.liftable (f := f ∘ source C) D hf).2 hr
  have ht := ha.continuousAt.tendsto
  rw [h₀] at ht
  refine ⟨L,ha,h₀,?_⟩
  filter_upwards [hh,ht.eventually H.supports_near] with z hh hs hz
  have hl := (H.level.eq_iff _).mp (hh hz).1
  exact ⟨hl,hs hl,(hh hz).2⟩

/-- Independent of any descent of the underlying connection. -/
theorem HodgeChart.separated_full (D : Specialization.Chart (f (source C 0)) k)
    (hf : ∀ i, RegularOverAlgebraics C.g (fun t => f (source C t) i)) (hr : k ≤ H.rank f) :
    (∃ᶠ y in 𝓝 0, H.separatedPoint f y) ∧
    (∃ᶠ y in 𝓝 0, BettiLevel S C W Q e V N y ∧ H.supports y ∧ ∀ i, IsAlgebraic ℚ (f (source C y) i)) := by
  obtain ⟨L,ha,h₀,hh⟩ := H.full_projection D hf hr
  have ht := ha.continuousAt.tendsto
  rw [h₀] at ht
  constructor
  · intro hn
    obtain ⟨z,hz,he,hn⟩ := ((separated_parameter (f (source C 0))).and_eventually (hh.and (ht.eventually hn))).exists
    obtain ⟨hl,hv,he⟩ := he hz.1
    exact hn ⟨hl,hv,he.symm ▸ hz,he.symm ▸ conjugate_separated hz⟩
  intro hn
  obtain ⟨z,⟨he,hn⟩,hz,hs⟩ := mem_closure_iff_nhds.mp (Specialization.algebraic_dense (f (source C 0))) _
    (hh.and (ht.eventually hn))
  obtain ⟨hl,hv,he⟩ := he (mem_parameterClosure.mpr hs)
  exact hn ⟨hl,hv,by rwa [he]⟩

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
