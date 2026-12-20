import ZilberPink.RealizedFamilyCompact

/-!
# The finite ends and infinity account for the entire obstruction to openness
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

/-- Uniformity on a fixed neighborhood of each deleted point and
outside some closed disk. A return condition can be included in D. -/
def StableEnds (D : Vec n → ℂ → Prop) (P : Finset ℂ) (t : Vec n) :=
  (∀ z ∈ P, ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ ∀ᶠ y in 𝓝 t, ∀ w ∈ U, D y w) ∧
    ∃ R : ℝ, ∀ᶠ y in 𝓝 t, ∀ w ∉ Metric.closedBall 0 R, D y w

theorem stableEnds_iff {D : Vec n → ℂ → Prop}
    (hc : ∀ K : Set ℂ, IsCompact K → K ⊆ punctured P → ∀ᶠ y in 𝓝 t, ∀ z ∈ K, D y z) :
    StableEnds D P t ↔ ∀ᶠ y in 𝓝 t, ∀ z, D y z := by
  constructor
  · rintro ⟨he,R,hr⟩
    choose U ho hu hd using fun z : ↥P => he z.val z.property
    let K := Metric.closedBall 0 R \ ⋃ i, U i
    have hk : IsCompact K := (isCompact_closedBall (0:ℂ) R).diff (isOpen_iUnion ho)
    have hp : K ⊆ punctured P := by
      intro z hz hw
      exact hz.2 (mem_iUnion_of_mem (⟨z,hw⟩ : ↥P) (hu ⟨z,hw⟩))
    filter_upwards [hr,eventually_all.mpr hd,hc K hk hp] with y hr hd hc z
    by_cases h : z ∈ Metric.closedBall 0 R
    · by_cases h' : z ∈ ⋃ i, U i
      · obtain ⟨i,hi⟩ := mem_iUnion.mp h'
        exact hd i z hi
      exact hc z ⟨h,h'⟩
    exact hr z h
  intro h
  exact ⟨fun z _ => ⟨univ,isOpen_univ,mem_univ _,h.mono fun _ hy w _ => hy w⟩,
    0,h.mono fun _ hy w _ => hy w⟩

variable [Fintype S] (H : HodgeChart C W Q B v e V x N S)

def HodgeChart.atEnds (_H : HodgeChart C W Q B v e V x N S) (t : Vec n) :=
  StableEnds (fun y z => BettiLevel S C W Q e V N y →
    (family C W v x.val N).Polar V.weight V.label (form V x) (flags C B) y z)
    (punctures (v ∘ source C) t) t

def HodgeChart.supports (_H : HodgeChart C W Q B v e V x N S) (t : Vec n) :=
  Filtered.realized (family C W v x.val N) (flags C B) (punctures (v ∘ source C)) V x t

theorem HodgeChart.ends_iff : ∀ᶠ t in 𝓝 0, BettiLevel S C W Q e V N t → H.supports t →
    (H.atEnds t ↔ ∀ᶠ y in 𝓝 t, BettiLevel S C W Q e V N y → H.supports y) := by
  filter_upwards [H.compact,eventually_eventually_nhds.mpr H.criterion] with t hc hd hL hS
  unfold HodgeChart.atEnds
  rw [stableEnds_iff (fun K hk hp => (hc hL hS K hk hp).mono fun _ hy z hz h => hy h z hz)]
  constructor
  · intro he
    filter_upwards [hd,he] with y h hy hl
    exact (h hl).2.mpr (fun z => hy z hl)
  intro hs
  filter_upwards [hd,hs] with y h hy z hl
  exact (h hl).2.mp (hy hl) z

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
