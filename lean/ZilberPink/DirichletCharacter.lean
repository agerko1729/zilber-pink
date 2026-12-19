import ZilberPink.CharacterCriterion
import ZilberPink.DirichletFlux
import ZilberPink.DirichletTruncation

/-!
# Reciprocal sign from stationary compact truncations
-/

namespace ZilberPink.Energy.Dirichlet

open Filter Set MeasureTheory
open scoped Topology

theorem Family.stationaryAt_moving {r : ℕ} {t : ℂ} {K : Set ℂ} (P : Family r K t)
    {g : ℂ → ℂ → ℂ} {D : ℂ → ℂ → ℝ} (he : ∀ᶠ s in 𝓝 t, P.InCoordinates s (g s) (D s)) :
    StationaryAt (fun s => ∫ y in g s '' K, D s y) t :=
  ⟨r,K,P,(P.energy_moving he).symm⟩

end ZilberPink.Energy.Dirichlet

namespace ZilberPink.Energy.Characters

open Filter Set MeasureTheory
open scoped Topology

theorem reciprocalSign_of_stationary_limit {Ω : Type*} [TopologicalSpace Ω] {A : PlaneAtlas Ω} {e : Ω → ℝ}
    (he : A.Regular e) (hp : ∀ x, 0 < e x)
    (h : ∀ i, Dirichlet.StationaryLimit (A.chart i).domain (e ∘ (A.chart i).lift)) : ReciprocalSign A e := by
  intro i f hf hc hs hn
  obtain ⟨m,hm⟩ := (h i).laplacian (A.chart i).open_domain (he i)
    (he.continuous.comp (A.chart i).cont).measurable (fun _ _ => hp _)
  have hp' : 0 ≤ ∫ z, f z ∂m := integral_nonneg hn
  rw [hm.parts f hf hc hs] at hp'
  exact neg_nonneg.mp hp'

open PathCover Hermitian Cut Motion

variable {B : Type} [TopologicalSpace B] [LocPathConnectedSpace B]
    {P : Finset ℂ} {q r : ℕ} (D : Family B q) {π : B → punctured P} (hc : IsCoveringMap π)
    (H : D.Branches π) (b : (D.sheets ℤ).Total) (hb : Positive (D.X b.proj) r b.label)

include H hb in
theorem Family.sign_of_stationary_limit
    (h : ∀ i, Dirichlet.StationaryLimit ((D.atlas b π hc).chart i).domain
      (D.energy b r ∘ ((D.atlas b π hc).chart i).lift)) :
    ReciprocalSign (D.atlas b π hc) (D.energy b r) :=
  reciprocalSign_of_stationary_limit (D.regular_energy H b hb _ (fun _ => rfl)) (D.energy_pos b r hb) h

end ZilberPink.Energy.Characters
