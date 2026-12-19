import ZilberPink.FrameClosure
import ZilberPink.ACCBoundedRows
import ZilberPink.ACCGenerated

/-!
# A uniform polynomial bound for complex rows

The uniform exponent is for fixed rank and degree.
Agreement of the integral equations is a separate
hypothesis from density of the bounded generators.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace MatrixRows

open MvPolynomial

variable {Γ : Type} [Group Γ] {r d : ℕ}

open Coordinates

theorem uniform_rows_of_generators (r d : ℕ) :
    ∃ n : ℕ, ∀ {Γ : Type} [Group Γ] (τ : Γ →* Matrix (Fin r) (Fin r) R) (G : Set (Mat r)) (H : ℕ),
      IntegralGenerators τ H → RationalGroup G → EquationsAgree τ d G → BoundedRows G d ((2+H)^n) := by
  obtain ⟨n,hn⟩ := uniform_index_and_basis r d
  refine ⟨n,?_⟩
  intro Γ _ τ G H hτ hG he
  obtain ⟨_,_,F,hF,J,hJ⟩ := hn τ H hτ
  exact (boundedRows_of_orbitBasis hJ hG he).mono hF

def castMatrices (T : Γ →* Matrix (Fin r) (Fin r) ℤ) : Γ →* Matrix (Fin r) (Fin r) R :=
  (Int.castRingHom R).mapMatrix.toMonoidHom.comp T

theorem generators_castMatrices (T : Γ →* Matrix (Fin r) (Fin r) ℤ) {S : Set Γ} {H : ℕ}
    (hs : Submonoid.closure S = ⊤) (h : ∀ g ∈ S, ∀ i j, ((T g) i j).natAbs ≤ H) :
    IntegralGenerators (castMatrices T) H :=
  ⟨S,denseMatrices_of_alphabet _ hs,fun g hg => ⟨T g,rfl,h g hg⟩⟩

theorem equationsAgree_of_castMatrices (T : Γ →* Matrix (Fin r) (Fin r) ℤ) {G : Set (Mat r)}
    (hT : ∀ g, (T g).map (Int.castRingHom ℂ) ∈ G)
    (hc : G ⊆ frameClosure (Set.range (fun g => (T g).map (Int.castRingHom ℂ)))) :
    EquationsAgree (castMatrices T) d G := by
  intro p
  have ht (g) : eval₂ (Int.castRingHom R) (coordinates (castMatrices T g)) p.val = 0 ↔
      eval₂ (Int.castRingHom ℂ) (coordinates ((T g).map (Int.castRingHom ℂ))) p.val = 0 := by
    change eval₂ (Int.castRingHom R) (Int.castRingHom R ∘ coordinates (T g)) p.val = 0 ↔
      eval₂ (Int.castRingHom ℂ) (Int.castRingHom ℂ ∘ coordinates (T g)) p.val = 0
    rw [← eval₂_comp,← eval₂_comp]
    exact (map_eq_zero_iff _ Int.cast_injective).trans (map_eq_zero_iff _ Int.cast_injective).symm
  refine ⟨fun h B hB => ?_,fun h g => (ht g).mpr (h _ (hT g))⟩
  rw [← eval_map]
  apply (hc hB).2
  rintro _ ⟨g,rfl⟩
  change eval (coordinates ((T g).map (Int.castRingHom ℂ))) _ = 0
  rw [eval_map]
  exact (ht g).mp (h g)

theorem uniform_rows_of_alphabet (r d : ℕ) :
    ∃ n : ℕ, ∀ {Γ : Type} [Group Γ] (T : Γ →* Matrix (Fin r) (Fin r) ℤ) (G : Set (Mat r)) (S : Set Γ) (H : ℕ),
      Submonoid.closure S = ⊤ → (∀ g ∈ S, ∀ i j, ((T g) i j).natAbs ≤ H) →
      RationalGroup G → (∀ g, (T g).map (Int.castRingHom ℂ) ∈ G) →
      G ⊆ frameClosure (Set.range (fun g => (T g).map (Int.castRingHom ℂ))) → BoundedRows G d ((2+H)^n) := by
  obtain ⟨n,hn⟩ := uniform_rows_of_generators r d
  refine ⟨n,?_⟩
  intro Γ _ T G S H hs h hG hT hc
  exact hn _ G H (generators_castMatrices T hs h) hG (equationsAgree_of_castMatrices T hT hc)

end MatrixRows

end
end ZilberPink.DyadicOrbit
