import ZilberPink.IntegralSpan
import ZilberPink.AVAdjoint

/-!
# Integral images under a fixed complex linear map

The map need not have rational coefficients. There is one finite
list of integral matrices independent of the source and target
subspaces. On an integral vector their outputs lie in every rational
subspace containing its complex image, and span that image.
-/

namespace ZilberPink.Coordinates.IntegralImages

open EndHodge Set
noncomputable section

variable {r s : ℕ}

abbrev SquareZ (r : ℕ) := Matrix (Fin r) (Fin r) ℤ
abbrev Coeff (r s : ℕ) (K : Type) := Matrix (Fin (s*s)) (Fin (r*r)) K

def lift (A : SquareZ r) : Mat r := A.map (Int.castRingHom ℂ)

def applyZ (F : Coeff r s ℤ) (A : SquareZ r) : SquareZ s := unpack (F.mulVec (pack A))

def evaluate (A : Mat r) : Coeff r s ℂ →ₗ[ℂ] Mat s where
  toFun F := unpack (F.mulVec (pack A))
  map_add' F G := by rw [Matrix.add_mulVec]; rfl
  map_smul' c F := by rw [Matrix.smul_mulVec]; rfl

theorem evaluate_lift (F : Coeff r s ℤ) (A : SquareZ r) :
    evaluate (lift A) (F.map (Int.castRingHom ℂ)) = lift (applyZ F A) := by
  ext i j
  change (∑ k, (F (Segre.index i j) k : ℂ) * ((pack A k : ℤ) : ℂ)) = ↑(∑ k, F (Segre.index i j) k * pack A k)
  simp only [Int.cast_sum,Int.cast_mul]

theorem evaluate_aut (F : Coeff r s ℂ) (A : SquareZ r) (σ : ℂ ≃+* ℂ) :
    evaluate (lift A) (F.map σ) = (evaluate (lift A) F).map σ := by
  ext i j
  change (∑ k, σ (F (Segre.index i j) k) * ((pack A k : ℤ) : ℂ)) = σ (∑ k, F (Segre.index i j) k * ((pack A k : ℤ) : ℂ))
  simp only [map_sum,map_mul,map_intCast]

def coeff (L : Mat r →ₗ[ℂ] Mat s) : Coeff r s ℂ :=
  LinearMap.toMatrix' ((unpackEquiv s).symm.toLinearMap.comp (L.comp (unpackEquiv r).toLinearMap))

theorem evaluate_coeff (L : Mat r →ₗ[ℂ] Mat s) (A : Mat r) : evaluate A (coeff L) = L A := by
  change unpack ((coeff L).mulVec (pack A)) = L A
  rw [coeff,LinearMap.toMatrix'_mulVec]
  change unpack (pack (L (unpack (pack A)))) = _
  rw [unpack_pack,unpack_pack]

def Stable (V : Submodule ℂ (Mat s)) : Prop :=
  ∀ (σ : ℂ ≃+* ℂ) A, A ∈ V → A.map σ ∈ V

private def constraints (L : Mat r →ₗ[ℂ] Mat s) : Submodule ℂ (Coeff r s ℂ) where
  carrier := {F | ∀ (V : Submodule ℂ (Mat s)), Stable V → ∀ A, L (lift A) ∈ V → evaluate (lift A) F ∈ V}
  zero_mem' := by intro V _ _ _; rw [map_zero]; exact V.zero_mem
  add_mem' := by intro F G hF hG V hv A h; rw [map_add]; exact V.add_mem (hF V hv A h) (hG V hv A h)
  smul_mem' := by intro c F hF V hv A h; rw [map_smul]; exact V.smul_mem c (hF V hv A h)

theorem exists_integral_maps (L : Mat r →ₗ[ℂ] Mat s) :
    ∃ k : ℕ, ∃ F : Fin k → Coeff r s ℤ, ∀ (A : SquareZ r) (V : Submodule ℂ (Mat s)),
      (Stable V → L (lift A) ∈ V → ∀ i, lift (applyZ (F i) A) ∈ V) ∧
      ((∀ i, lift (applyZ (F i) A) ∈ V) → L (lift A) ∈ V) := by
  have hL : coeff L ∈ constraints L := fun _ _ _ h => (evaluate_coeff L _).symm ▸ h
  obtain ⟨k,f,_,he,hi⟩ := FixedSpan.integral_basis (constraints L) (by
    intro σ B hB V hv A h
    rw [evaluate_aut]
    exact hv σ _ (hB V hv A h))
  choose g hg using hi
  let F : Fin k → Coeff r s ℤ := g
  have hF (i) : (F i).map (Int.castRingHom ℂ) = f i := Matrix.ext (hg i)
  refine ⟨k,F,fun A V => ⟨fun hV hv i => ?_,fun hv => ?_⟩⟩
  · have hb : f i ∈ constraints L := he ▸ Submodule.subset_span (mem_range_self i)
    rw [← evaluate_lift,hF]
    exact hb V hV A hv
  have ht : constraints L ≤ V.comap (evaluate (lift A)) := by
    rw [← he,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    change evaluate (lift A) (f i) ∈ V
    rw [← hF,evaluate_lift]
    exact hv i
  rw [← evaluate_coeff]
  exact ht hL

end
end ZilberPink.Coordinates.IntegralImages
