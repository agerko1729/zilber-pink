import ZilberPink.ACCRowDefs
import ZilberPink.ACCEquations
import ZilberPink.ACCLinearDescent
import ZilberPink.TensorConjugates

/-!
# The same integral rows span the complex evaluation space

Equality of integral relations on the two images and
automorphism invariance of the complex group suffice.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace MatrixRows

open MvPolynomial

variable {Γ : Type} [Group Γ] {r d : ℕ}

open Coordinates ShortRows

variable {τ : Γ →* Matrix (Fin r) (Fin r) R} {G : Set (Mat r)}
    {F : Frame (Poly.width r d)} {J : Finset (Fin (Poly.width r d))}

theorem evaluation_map (T : Mat r) (σ : ℂ ≃+* ℂ) : σ ∘ evaluation d T = evaluation d (T.map σ) := by
  funext i
  change σ.toRingHom (eval (coordinates T) (Poly.basis ℂ r d i).val) =
    eval (coordinates (T.map σ)) (Poly.basis ℂ r d i).val
  rw [Poly.basis_val,MvPolynomial.map_eval,map_monomial,map_one σ.toRingHom]
  rfl

private theorem int_dot {n : ℕ} (u v : ZVec n) :
    dotProduct (fun i => (u i:ℂ)) (fun i => (v i:ℂ)) = (dotProduct u v:ℤ) := by
  simp only [dotProduct,Int.cast_sum,Int.cast_mul]

theorem boundedRows_of_orbitBasis (h : OrbitBasis (coefficientAction τ d) F J)
    (hg : RationalGroup G) (he : EquationsAgree τ d G) : BoundedRows G d F.weight := by
  let U (i : Fin (Poly.width r d)) := if i ∈ J then 0 else F.cov i
  have hb (i j) : (U i j).natAbs ≤ F.weight := by
    unfold U
    split
    · simp
    exact (entry_le_height _ _).trans (F.cov_bound _)
  refine ⟨U,hb,FixedSpan.span_eq_of_integral_relations ?_ ?_ ?_⟩
  · rintro σ _ ⟨i,rfl⟩
    exact ⟨i,funext fun j => (map_intCast σ (U i j)).symm⟩
  · rintro σ _ ⟨T,hT,rfl⟩
    exact ⟨T.map σ,hg.map_mem σ hT,(evaluation_map T σ).symm⟩
  intro v
  have h₁ : (∀ x ∈ Set.range (fun i j => (U i j:ℂ)), dotProduct x (fun i => (v i:ℂ)) = 0) ↔
      ∀ i ∉ J, dotProduct (F.cov i) v = 0 := by
    constructor
    · intro hr i hi
      have hh := hr _ (Set.mem_range_self i)
      simpa only [int_dot,U,if_neg hi,Int.cast_eq_zero] using hh
    rintro hr _ ⟨i,rfl⟩
    rw [int_dot,Int.cast_eq_zero]
    unfold U
    split
    · simp
    exact hr _ ‹_›
  rw [h₁,← mem_equations h]
  change (∀ g, eval₂ (Int.castRingHom R) (coordinates (τ g)) (Poly.decode ℤ r d v).val = 0) ↔ _
  rw [he (Poly.decode ℤ r d v)]
  constructor
  · rintro hv _ ⟨T,hT,rfl⟩
    exact (evaluation_integral T v).trans (hv T hT)
  intro hv T hT
  exact (evaluation_integral T v).symm.trans (hv _ ⟨T,hT,rfl⟩)

end MatrixRows

end
end ZilberPink.DyadicOrbit
