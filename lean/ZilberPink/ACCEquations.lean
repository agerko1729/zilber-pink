import ZilberPink.ACCPresentation
import ZilberPink.ACCCoefficients
import ZilberPink.ACCFrameBasis
import ZilberPink.ABWOrbit

/-!
# Integral equations and a basis of polynomial functions

In an adapted frame the kernel coordinates give all
integral relations of the fixed degree. The remaining
coordinates restrict to a basis of the dyadic lattice.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace MatrixRows

open MvPolynomial

variable {Γ : Type} [Group Γ] {r d : ℕ}

open ShortRows

variable {τ : Γ →* Matrix (Fin r) (Fin r) R} {F : Frame (Poly.width r d)} {J : Finset (Fin (Poly.width r d))}

def framePolynomial (F : Frame (Poly.width r d)) (i : Fin (Poly.width r d)) : Poly ℤ r d :=
  Poly.decode ℤ r d (F.vec i)

theorem framePolynomial_bound (F : Frame (Poly.width r d)) (i : Fin (Poly.width r d)) (e) :
    ((framePolynomial F i).val.coeff e).natAbs ≤ F.weight :=
  (Poly.coeff_bound _ _).trans (F.vec_bound _)

theorem project_eval (v : ZVec (Poly.width r d)) (g : Γ) :
    (project τ d (column v)).val g = eval₂ (Int.castRingHom R) (coordinates (τ g)) (Poly.decode ℤ r d v).val := by
  rw [← eval_map,Poly.map_decode]
  rfl

theorem kernel_frame (h : OrbitBasis (coefficientAction τ d) F J) : F.space J = (project τ d).ker :=
  h.1.trans (presentation τ d).ker_eq.symm

def restrictionBasis (h : OrbitBasis (coefficientAction τ d) F J) :
    Basis {j : Fin (Poly.width r d) // j ∉ J} R (lattice τ d) :=
  F.quotientBasis J (project τ d) (kernel_frame h) (presentation τ d).surjective

theorem restrictionBasis_apply (h : OrbitBasis (coefficientAction τ d) F J) (i) (g : Γ) :
    (restrictionBasis h i).val g = eval₂ (Int.castRingHom R) (coordinates (τ g)) (framePolynomial F i).val := by
  rw [restrictionBasis,Frame.quotientBasis_apply,project_eval]
  rfl

def equations (τ : Γ →* Matrix (Fin r) (Fin r) R) (d : ℕ) : Set (Poly ℤ r d) :=
  {p | ∀ g, eval₂ (Int.castRingHom R) (coordinates (τ g)) p.val = 0}

theorem mem_equations (h : OrbitBasis (coefficientAction τ d) F J) (v : ZVec (Poly.width r d)) :
    Poly.decode ℤ r d v ∈ equations τ d ↔ ∀ i ∉ J, dotProduct (F.cov i) v = 0 := by
  have he : Poly.decode ℤ r d v ∈ equations τ d ↔ column v ∈ F.space J := by
    rw [kernel_frame h,LinearMap.mem_ker]
    constructor
    · intro hh
      apply Subtype.ext
      funext g
      rw [project_eval (τ := τ) v g,hh g]
      rfl
    intro hh g
    rw [← project_eval (τ := τ) v g,hh]
    rfl
  simp only [he,Frame.mem_space,Frame.eval,test_column,Int.cast_eq_zero]

theorem frame_equation (h : OrbitBasis (coefficientAction τ d) F J) {j} (hj : j ∈ J) :
    framePolynomial F j ∈ equations τ d := by
  apply (mem_equations h _).mpr
  intro i hi
  rw [F.pairing,if_neg (show i ≠ j from fun he => hi (he.symm ▸ hj))]

private theorem expand_integral {q : ℕ} (F : Frame q) (v : ZVec q) :
    ∑ j, (dotProduct (F.cov j) v) • F.vec j = v := by
  funext k
  apply Int.cast_injective (α := R)
  have he := congrFun (F.expand (column v)) k
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Frame.eval,test_column,Int.cast_sum,Int.cast_mul,column] using he

theorem equations_le_span (h : OrbitBasis (coefficientAction τ d) F J) :
    equations τ d ⊆ Submodule.span ℤ (framePolynomial F '' (J : Set _)) := by
  intro p hp
  obtain ⟨v,rfl⟩ := (Poly.decode ℤ r d).surjective p
  have hv := (mem_equations h _).mp hp
  rw [← expand_integral F v,map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul]
  by_cases hi : i ∈ J
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hi,rfl⟩)
  simp [hv i hi]

theorem test_equations (h : OrbitBasis (coefficientAction τ d) F J) {K : Type} [CommRing K]
    (T : Matrix (Fin r) (Fin r) K) :
    (∀ p ∈ equations τ d, eval₂ (Int.castRingHom K) (coordinates T) p.val = 0) ↔
      ∀ i ∈ J, eval₂ (Int.castRingHom K) (coordinates T) (framePolynomial F i).val = 0 := by
  refine ⟨fun he _ hi => he _ (frame_equation h hi),fun he p hp => ?_⟩
  let L := (eval₂Hom (Int.castRingHom K) (coordinates T)).toAddMonoidHom.toIntLinearMap.comp (Poly ℤ r d).subtype
  have hh : Submodule.span ℤ (framePolynomial F '' (J : Set _)) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact he i hi
  exact hh (equations_le_span h hp)

end MatrixRows

end
end ZilberPink.DyadicOrbit
