import ZilberPink.CuspGeneralProduct
import ZilberPink.CuspBranchesEquation

/-!
# Control of simultaneous singular moduli with algebraic oblique slopes
-/

namespace ZilberPink.Legendre.CuspGeneral

open Filter CM Delta Set CuspBalance CuspBranches RatioLog
open scoped Topology
noncomputable section

open AtInfinity Polynomial

variable {I : Type} [Fintype I]
variable {d e : I → ℕ} {u : I → ℂ} {P Q : Polynomial ℂ} {R : Bivar}

structure Admissible (d e : I → ℕ) (u : I → ℂ) (P Q : Polynomial ℂ) (R : Bivar) : Prop where
  left_pos : ∀ i, 0 < d i
  right_pos : ∀ i, 0 < e i
  nonzero : ∀ i, u i ≠ 0
  left : Axis P
  right : Axis Q
  lower : Lower d e P.natDegree Q.natDegree R

theorem Admissible.twisted (h : Admissible d e u P Q R) (ha : ∀ i, IsAlgebraic ℚ (u i)) (σ : ℂ ≃+* ℂ) :
    ∃ B : ℕ, ∀ (n : ℕ) (x y : ℂ), Dominant n x y →
      value (AtInfinity.twist σ (relation d e u P Q R)) (jInvariant x) (jInvariant y) = 0 → Controlled B x y := by
  obtain ⟨B,K,k,hK,hb⟩ := gap_axes h.left_pos h.right_pos (u:=σ ∘ u)
    (fun i => (map_ne_zero σ).mpr (h.nonzero i))
    (fun i => ((ha i).isIntegral.map σ.toRingHom.toRatAlgHom).isAlgebraic) (h.left.map σ) (h.right.map σ)
  simp only [natDegree_map_eq_of_injective (f:=σ.toRingHom) σ.injective] at hb
  have hs := lower_small (h.lower.twist σ) K hK k
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hb.and hs)
  refine ⟨max B N,fun n x y hxy hh => ?_⟩
  by_cases hx : discIndex x ≤ max B N
  · exact .inl hx
  by_cases hy : discIndex y ≤ max B N
  · exact .inr (.inl hy)
  refine .inr (.inr ?_)
  by_contra hn
  obtain ⟨hl,hr⟩ := hN n (by have := hxy.2.2.1; omega)
  have hu := hl x y hxy (by omega) (by omega) (fun hm => hn (hm.mono (le_max_left ..)))
  rw [value_twisted_relation,sub_eq_zero] at hh
  rw [hh] at hu
  exact (hr _ _ hxy.size).not_ge hu

theorem Admissible.controlled_algebraic (h : Admissible d e u P Q R) (ha : ∀ i, IsAlgebraic ℚ (u i)) :
    ∃ B : ℕ, ∀ x ∈ exceptional, ∀ y ∈ exceptional,
      value (relation d e u P Q R) (jInvariant x) (jInvariant y) = 0 → Controlled B x y := by
  obtain ⟨U,hU,hu⟩ := finite_twists (relation d e u P Q R)
  choose b hb using h.twisted ha
  obtain ⟨B,hB⟩ := (hU.image b).bddAbove
  refine ⟨B,fun x hx y hy hxy => ?_⟩
  obtain ⟨σ,hσ⟩ := exists_dominant hx hy
  obtain ⟨τ,hτ,H⟩ := hu σ
  exact (hb τ _ _ _ hσ (H x hx y hy hxy)).of_map hx hy (hB ⟨τ,hτ,rfl⟩)

end
end ZilberPink.Legendre.CuspGeneral
