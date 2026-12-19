import ZilberPink.RiemannTowerModel
import ZilberPink.RiemannFieldFixed

/-!
# Descent of a pointed tower over a specified field
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
open Trace

namespace Model

variable {P : Finset ℂ} {n : ℕ} (M : Model P n) (x : M.Ω)

variable (hP : ∀ a ∈ P, IsAlgebraic ℚ a) (hz : IsAlgebraic ℚ (M.π x).val)
    {H : Type} [Group H] (ρ : M.fundamental x →* H) (E : IntermediateField ℚ Kbar)

def StableKernel : Prop :=
  ∀ g : galoisGroup (M.π x), g.val ∈ E.fixingSubgroup → ∀ a,
    galoisAction hP hz g a ∈ ρ.ker.map (M.projection x) ↔ a ∈ ρ.ker.map (M.projection x)

theorem exists_tower_over [PathConnectedSpace M.Ω] [Finite H] [TopologicalSpace H] [DiscreteTopology H]
    (hb : HasBasis M.Ω) (he : E.fixingSubgroup ≤ galoisGroup (M.π x)) (hc : Continuous ρ)
    (hs : M.StableKernel x hP hz ρ E) :
    ∃ T : Tower M x, T.Realizes ρ ∧ Defined E T.u := by
  obtain ⟨T,h,h₁,h₂⟩ := M.exists_tower x hb hP ρ hc
  obtain ⟨d,F,hF⟩ := exists_pointed h₁ h₂ T.u hz
  let A : Arrow (of F) M := ⟨T.A.map,T.A.continuous,T.A.proj⟩
  let L : Tower M x :=
    { d := d, N := of F, path := T.path, u := T.u, A := A, atMark := T.atMark, cover := T.cover }
  haveI : PathConnectedSpace L.N.Ω := L.path
  refine ⟨L,h,defined_of_pointed E L.u hP hz he fun σ hσ => ?_⟩
  obtain ⟨_,g,hg,hg'⟩ := hσ
  let k : galoisGroup (M.π x) := ⟨g,he hg⟩
  apply (hF σ).mpr
  intro a
  rw [← galoisAction_eq hP hz k σ hg',T.fixed_iff ρ h,T.fixed_iff ρ h]
  exact hs k hg a

theorem stableKernel_of_tower (T : Tower M x) (h : T.Realizes ρ) (ht : Defined E T.u) :
    M.StableKernel x hP hz ρ E := by
  intro g hg a
  let σ := extension g
  have hs := (ht.pointed σ ⟨σ.property,_,hg,extends_extension g⟩).mem
  rw [← T.fixed_iff ρ h,← T.fixed_iff ρ h,galoisAction_eq hP hz g σ (extends_extension g)]
  exact hs a

end Model

end
end ZilberPink.RiemannCover
