import ZilberPink.BBTModularFrame
import ZilberPink.PeriodFunctions

/-!
# Descending a projected modular invariant to the period quotient
-/

namespace ZilberPink.Legendre.Modular

open Coordinates UpperCharts DomainQuotient Set Filter Topology
open scoped Matrix.Norms.Elementwise Topology
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {D : Set (polarizedFrames w a Q)} {Γ : Subgroup (RationalChange r)}

theorem exists_projection_coordinate (P : MTQuotient r 2)
    (hp : IsQuotientMap (DomainQuotient.project (Γ := Γ) (D := D)))
    (hΓ : ∀ e ∈ Γ, P.Respects e.l ∧ ∃ f ∈ level, P.l e.l = f.l)
    (hd : ∀ C : D, ∃ B, Displays P a C.val.val B) :
    ∃ G : DomainQuotient Γ D → ℂ, Continuous G ∧ (∀ u, Holomorphic univ u G) ∧
      ∀ C : D, G (DomainQuotient.project C) = projectedJ P a C.val.val := by
  choose R hR using (surjective_project (Γ := Γ) (D := D))
  let G := fun u => projectedJ P a (R u).val.val
  have he (C : D) : G (DomainQuotient.project C) = projectedJ P a C.val.val := by
    let T := R (DomainQuotient.project C)
    have h : PolarizedQuotient.mk Γ C.val = PolarizedQuotient.mk Γ T.val :=
      congrArg Subtype.val (hR (DomainQuotient.project C)).symm
    obtain ⟨e,he,h⟩ := (PolarizedQuotient.mk_eq_iff Γ _ _).mp h
    obtain ⟨hr,f,hf,hh⟩ := hΓ e he
    obtain ⟨B,hB⟩ := hd C
    exact hB.translated hr hh hf (h 1)
  have hc : Continuous (fun C : D => C.val.val) := continuous_subtype_val.comp continuous_subtype_val
  have ht (C : D) : ∃ H : Mat r → ℂ, AnalyticAt ℂ H C.val.val ∧
      ∀ᶠ B in 𝓝 C, H B.val.val = G (DomainQuotient.project B) := by
    obtain ⟨B,hB⟩ := hd C
    obtain ⟨H,hH,h⟩ := hB.extension
    exact ⟨H,hH,((hc.tendsto C).eventually h).mono fun B h => (h (hd B)).trans (he B).symm⟩
  refine ⟨G,?_,?_,he⟩
  · rw [hp.continuous_iff,continuous_iff_continuousAt]
    intro C
    obtain ⟨H,hH,h⟩ := ht C
    have hv : ContinuousAt (fun C : D => H C.val.val) C :=
      hH.continuousAt.comp_of_eq hc.continuousAt rfl
    exact hv.congr_of_eventuallyEq (h.mono fun _ he => he.symm)
  intro u
  obtain ⟨C,rfl⟩ := surjective_project u
  obtain ⟨H,hH,h⟩ := ht C
  exact ⟨C,rfl,H,hH,h.mono fun _ he _ => he⟩

end
end ZilberPink.Legendre.Modular
