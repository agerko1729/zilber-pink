import ZilberPink.RiemannTower

/-!
# Realization of the finite kernel cover over a projected curve
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
open Trace

namespace Model

variable {P : Finset ℂ} {n : ℕ} (M : Model P n) (x : M.Ω)

variable [PathConnectedSpace M.Ω] {H : Type} [Group H] [Finite H] [TopologicalSpace H] [DiscreteTopology H]

theorem exists_tower (hb : HasBasis M.Ω) (hP : ∀ a ∈ P, IsAlgebraic ℚ a)
    (ρ : M.fundamental x →* H) (hc : Continuous ρ) :
    ∃ T : Tower M x, T.Realizes ρ ∧ T.N.IsArithmetic ∧ T.N.HasConjugates := by
  let h := ρ.comp (eta _)
  let f := h.rangeRestrict
  let Y := NormalCover.sheets f hb
  let p := NormalCover.projection f hb
  let y := NormalCover.origin f hb
  haveI : PathConnectedSpace Y.Total := NormalCover.connected f hb h.rangeRestrict_surjective
  letI := (isOpen_punctured P).locPathConnectedSpace
  have ht := Energy.Characters.covering_comp (hasBasis_of_isOpen (isOpen_punctured P)) M.S.cover Y.covering
  have hf : ((M.π ∘ p) ⁻¹' {M.π x}).Finite := by
    refine (finite_range (fun a : M.layer (M.π x) × h.range => (⟨a.1.val,a.2⟩ : Y.Total))).subset ?_
    rintro ⟨t,v⟩ he
    exact ⟨(⟨t,he⟩,v),rfl⟩
  obtain ⟨S⟩ := exists_sheets ht (M.π x) hf
  obtain ⟨d,L,h₁,h₂⟩ := S.exists_arithmetic_coordinates hP
  let N := of L
  let A : Arrow N M := ⟨p,Y.covering.continuous,fun _ => rfl⟩
  let T : Tower M x :=
    { d := d, N := N, path := inferInstanceAs (PathConnectedSpace Y.Total), u := ⟨y,rfl⟩,
      A := A, atMark := rfl, cover := Y.covering }
  refine ⟨T,T.of_ordinary ρ hc ?_,h₁,h₂⟩
  intro a
  refine (M.composite_fix p Y.covering y S L a).trans ?_
  have he := NormalCover.endpoint_eq f hb a 1
  have he' : Y.covering.monodromy (1 : FundamentalGroup M.Ω x).toPath ⟨y,rfl⟩ = ⟨y,rfl⟩ :=
    congrFun Y.covering.monodromy_refl _
  rw [he',map_one] at he
  exact he.trans ⟨fun hh => congrArg Subtype.val hh,fun hh => Subtype.ext hh⟩

end Model

end
end ZilberPink.RiemannCover
