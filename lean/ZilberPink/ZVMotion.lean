import ZilberPink.ZVMap
import ZilberPink.ZVDilatation

/-!
# Diffeomorphisms of marked planar domains

Both directions admit equivariant lifts. The inverse
identities are required only on the open bases.
-/

namespace ZilberPink.Energy.Cut

open Set Filter Hermitian Function
open scoped Topology

noncomputable section

variable {F Ω Θ Ξ : Type*} [TopologicalSpace Ω] [TopologicalSpace Θ] [TopologicalSpace Ξ]
  {X : FlatCover F Ω} {Y : FlatCover F Θ} {Z : FlatCover F Ξ}

def MarkedMap.trans (φ : MarkedMap X Y) (ψ : MarkedMap Y Z) : MarkedMap X Z where
  base := ψ.base ∘ φ.base
  bij := ψ.bij.comp φ.bij
  smooth := fun z hz => (ψ.smooth _ (φ.bij.mapsTo hz)).comp z (φ.smooth _ hz)
  lift := ψ.lift ∘ φ.lift
  continuous := ψ.continuous.comp φ.continuous
  proj := fun p => (ψ.proj (φ.lift p)).trans (congrArg ψ.base (φ.proj p))
  equivariant := fun a p => by simp only [comp_apply,φ.equivariant,ψ.equivariant]

structure MarkedMotion (X : FlatCover F Ω) (Y : FlatCover F Θ) where
  forward : MarkedMap X Y
  backward : MarkedMap Y X
  left_inv : ∀ z ∈ X.base, backward.base (forward.base z) = z
  right_inv : ∀ z ∈ Y.base, forward.base (backward.base z) = z

namespace MarkedMotion

variable (φ : MarkedMotion X Y)

def symm : MarkedMotion Y X := ⟨φ.backward,φ.forward,φ.right_inv,φ.left_inv⟩

def trans (ψ : MarkedMotion Y Z) : MarkedMotion X Z where
  forward := φ.forward.trans ψ.forward
  backward := ψ.backward.trans φ.backward
  left_inv := fun _ hz => (congrArg φ.backward.base (ψ.left_inv _ (φ.forward.bij.mapsTo hz))).trans (φ.left_inv _ hz)
  right_inv := fun _ hz => (congrArg ψ.forward.base (φ.right_inv _ (ψ.backward.bij.mapsTo hz))).trans (ψ.right_inv _ hz)

theorem inverse_derivative {z : ℂ} (hz : z ∈ Y.base) :
    (fderiv ℝ φ.forward.base (φ.backward.base z)).comp (fderiv ℝ φ.backward.base z) =
      ContinuousLinearMap.id ℝ ℂ := by
  have he : φ.forward.base ∘ φ.backward.base =ᶠ[𝓝 z] id :=
    mem_of_superset (Y.open_base.mem_nhds hz) φ.right_inv
  rw [← fderiv_comp z ((φ.forward.smooth _ (φ.backward.bij.mapsTo hz)).differentiableAt one_ne_zero)
    ((φ.backward.smooth _ hz).differentiableAt one_ne_zero),he.fderiv_eq,fderiv_id]

theorem bounded_backward {K : ℝ} (h : φ.forward.Bounded K) : φ.backward.Bounded K := fun _ hz =>
  Dilatation.inverse (φ.inverse_derivative hz) (h _ (φ.backward.bij.mapsTo hz))

variable [Group F] {r : ℕ} {ρ : F →* Mat r} {K : ℝ}

theorem compare (hK : 0 < K) (h : φ.forward.Bounded K) (hne : (wholeValues X ρ).Nonempty) :
    (wholeValues Y ρ).Nonempty ∧ wholeEnergy X ρ ≤ K*wholeEnergy Y ρ ∧
      wholeEnergy Y ρ ≤ K*wholeEnergy X ρ := by
  have hg := φ.bounded_backward h
  have ht := φ.backward.nonempty hg hne
  exact ⟨ht,φ.forward.whole_le hK h ht,φ.backward.whole_le hK hg hne⟩

theorem log_compare (hK : 0 < K) (h : φ.forward.Bounded K)
    (hne : (wholeValues X ρ).Nonempty) (hp : 0 < wholeEnergy X ρ) :
    0 < wholeEnergy Y ρ ∧ |Real.log (wholeEnergy Y ρ) - Real.log (wholeEnergy X ρ)| ≤ Real.log K := by
  obtain ⟨_,hl,hu⟩ := φ.compare hK h hne
  have hp' : 0 < wholeEnergy Y ρ := pos_of_mul_pos_right (hp.trans_le hl) hK.le
  have h₁ := Real.log_le_log hp hl
  have h₂ := Real.log_le_log hp' hu
  rw [Real.log_mul hK.ne' hp'.ne'] at h₁
  rw [Real.log_mul hK.ne' hp.ne'] at h₂
  exact ⟨hp',abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem zero (hK : 0 < K) (h : φ.forward.Bounded K) (hne : (wholeValues X ρ).Nonempty)
    (hp : wholeEnergy X ρ = 0) : wholeEnergy Y ρ = 0 := by
  obtain ⟨hy,_,hu⟩ := φ.compare hK h hne
  rw [hp,mul_zero] at hu
  exact le_antisymm hu (wholeEnergy_nonneg hy)

end MarkedMotion
end
end ZilberPink.Energy.Cut
