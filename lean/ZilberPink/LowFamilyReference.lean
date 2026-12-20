import ZilberPink.LowFamilyCoincidence

/-!
# Reference Weil operators on the covering of matrix representations
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates PathCover Fuchsian Fuchsian.Infinitesimal

namespace Family

variable {B : Type} [TopologicalSpace B] {q r : ℕ} (D : Family B q) {x y : B}

open BoundaryFamily Equations.Filtered AffineLine
variable {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {b c d : (D.sheets (Mat r)).Total} {S : Set (Path (D.X b.proj).w (D.X b.proj).w)}

variable {L : Mat r}

/-- The reference matrix need not be the Hodge basis of any
variation over the current fiber. Its Weil operator must belong
to the linear span of the marked image. -/
def supported (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (L : Mat r) :
    Set (D.sheets (Mat r)).Total :=
  {b ∈ D.possible w a Q | torusOperator w a L Complex.I ∈ Submodule.span ℂ (range b.label)}

theorem near_supported (hm : D.stationary) (hb : b ∈ D.supported w a Q L)
    (hs : S.Finite) (hg : Generates S)
    {V : Variation (model (D.X b.proj).P) r} (hv : D.represents b w a Q V) :
    ∀ᶠ c in 𝓝 b, c ∈ D.supported w a Q L ↔ Carries V (D.X b.proj).w S (D.X c.proj).P := by
  filter_upwards [D.near_aligned hm hs] with c hc
  obtain ⟨e,he⟩ := hc
  have hf := D.possible_iff_carries hm hg he hv
  exact ⟨fun h => hf.mp h.1,fun h => ⟨hf.mpr h,(D.aligned_range he).symm ▸ hb.2⟩⟩

theorem poles_near (b : (D.sheets (Mat r)).Total) :
    ∀ᶠ c in 𝓝 b, Finset.univ.image (D.branch b.proj c.proj) = (D.X c.proj).P := by
  filter_upwards [(D.sheets (Mat r)).covering.continuous.continuousAt.eventually (D.local_branch b.proj)] with c hc
  apply Finset.coe_injective
  rw [Finset.coe_image,Finset.coe_univ,image_univ,hc.2]

theorem poles_tendsto (b : (D.sheets (Mat r)).Total) :
    Tendsto (fun c : (D.sheets (Mat r)).Total => D.branch b.proj c.proj) (𝓝 b) (𝓝 (D.sites b.proj : Fin q → ℂ)) := by
  rw [← D.center]
  exact ((D.local_branch b.proj).self_of_nhds.1.comp (D.sheets (Mat r)).covering.continuous.continuousAt).tendsto

end Family
end
end ZilberPink.Energy.Characters
