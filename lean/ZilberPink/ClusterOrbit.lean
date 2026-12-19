import ZilberPink.ClusterMass
import ZilberPink.ClusterSet

/-!
# Concentration of embedding mass on prescribed choices in each fiber

Only a single specialized equation is required
to have transitive action over the coefficient
field and the projected coordinate.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster

open Polynomial
noncomputable section
open scoped NumberField

open Separation Plane

variable {E : CoeffField} {m N : ℕ} {z : ℂ} {S : Finset ℂ}

def Packets (E : CoeffField) (z : ℂ) (S : Finset ℂ) (H K : ℝ) (p : ℂ → Polynomial ℂ) : Prop :=
  ∀ x, (p z).eval x = 0 → ∃ (J : CoeffField) (_ : NumberField J), E ≤ J ∧ z ∈ J ∧ x ∈ J ∧
    ∀ (F : CoeffField) [NumberField F], J ≤ F → ∀ y : ℂ → ℂ, (∀ t ∈ S, (p t).eval (y t) = 0) →
      0 < mass (selected E F z x S y) ∧ H ≤ (p z).natDegree * K * mass (selected E F z x S y)

theorem ConjugateSet.packets (h : ConjugateSet E m N S) (hz : z ∈ S) {p : ℂ → Polynomial ℂ}
    (he : ∀ (τ : ℂ ≃+* ℂ), (∀ a : E, τ (a:ℂ) = a) → (p z).map τ.toRingHom = p (τ z))
    (hf : ∀ (J : CoeffField) [NumberField J], E ≤ J → z ∈ J → ∃ v : Polynomial J, view v = p z)
    (hm : (p z).Monic) (ht : Transitive E z (p z))
    {H K : ℝ} (hH : 0 ≤ H) (hK : (Module.finrank ℚ E:ℝ)*m*H ≤ K) : Packets E z S H K p := by
  obtain ⟨D,hD,hE,hz',hd⟩ := h.field z hz
  letI := hD
  obtain ⟨v,hv⟩ := hf D hE hz'
  have hm' : v.Monic := by
    apply (algebraMap D ℂ).injective
    rw [← leadingCoeff_map_of_injective (algebraMap D ℂ).injective,map_one]
    change (view v).Monic
    rwa [hv]
  have hd' : v.natDegree = (p z).natDegree := by rw [← hv,view,hm'.natDegree_map]
  intro x hx
  have hx' : v.eval₂ (algebraMap D ℂ) x = 0 := by
    rw [← eval_map]
    change (view v).eval x = 0
    rwa [hv]
  obtain ⟨J,hJ,hDJ,hx',hdJ⟩ := Energy.Characters.Equation.field_of_root hm' hx'
  letI := hJ
  refine ⟨J,hJ,hE.trans hDJ,hDJ hz',hx',?_⟩
  intro F hF hJF y hy
  have hc (t : ℂ) (ht' : t ∈ S) : ∃ τ : ℂ ≃+* ℂ, (∀ a : E, τ (a:ℂ) = a) ∧ τ z = t ∧ τ x = y t := by
    obtain ⟨τ,hτ,hzt⟩ := h.orbit z hz t ht'
    have hx'' : (p z).eval (τ.symm (y t)) = 0 := by
      apply τ.toRingHom.injective
      rw [map_zero,← eval₂_at_apply,← eval_map,he τ hτ,hzt]
      simpa using hy t ht'
    obtain ⟨ρ,hρ,hρz,hρx⟩ := ht _ _ hx hx''
    exact ⟨ρ.trans τ,fun a => by simp [hρ,hτ],by simp [hρz,hzt],by simp [hρx]⟩
  let R := mass (selected E F z x S y)
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr h.pos
  have hR : (N:ℝ) ≤ Module.finrank ℚ J * R :=
    (Nat.cast_le.mpr h.count).trans (selected_mass (hE.trans hDJ) hJF (hDJ hz') hx' hc)
  have hp : 0 < R := pos_of_mul_pos_right (hN.trans_le hR) (Nat.cast_nonneg _)
  refine ⟨hp,?_⟩
  rw [hd'] at hdJ
  have hh : Module.finrank ℚ J ≤ Module.finrank ℚ E*m*N*(p z).natDegree :=
    hdJ.trans (Nat.mul_le_mul_right _ hd)
  apply (mul_le_mul_iff_right₀ hN).mp
  calc
    _ ≤ (Module.finrank ℚ J:ℝ)*R*H := mul_le_mul_of_nonneg_right hR hH
    _ ≤ ((Module.finrank ℚ E:ℝ)*m*N*(p z).natDegree)*R*H :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hh) hp.le) hH
    _ = (N:ℝ)*((p z).natDegree*((Module.finrank ℚ E:ℝ)*m*H)*R) := by ring
    _ ≤ _ := by gcongr

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster
