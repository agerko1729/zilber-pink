import ZilberPink.RealCMSlopes

/-!
# Real directions that are algebraic in projective space
-/

namespace ZilberPink.Legendre.RealCM

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates Factors ModelObj TriangleCusp AffineLine
variable {k : ℕ} {Y : Subvariety (power k).X}

open MvPolynomial
variable {v : Vec k} {j : Fin k}

def AlgebraicRay (v : Vec k) : Prop :=
  ∃ a : ℂ, a ≠ 0 ∧ ∀ l, IsAlgebraic ℚ (a * v l)

theorem AlgebraicRay.ratio (h : AlgebraicRay v) (j i : Fin k) (hi : v i ≠ 0) :
    ∃ a : ℂ, IsAlgebraic ℚ a ∧ v j = a * v i := by
  obtain ⟨z,hz,ha⟩ := h
  have he : z*v j/(z*v i) = v j/v i := mul_div_mul_left _ _ hz
  exact ⟨v j / v i,he ▸ mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).div_mem
    (mem_algebraicClosure_iff.mpr (ha j)) (mem_algebraicClosure_iff.mpr (ha i))),(div_mul_cancel₀ _ hi).symm⟩

theorem AlgebraicRay.linked (h : AlgebraicRay v) (j : Fin k)
    (hz : ∀ i l, v i = 0 → v l = 0 → i = l) : Linked v j := by
  right
  by_cases he : ∃ i, v i = 0
  · obtain ⟨i,hi⟩ := he
    exact ⟨i,fun l hl => h.ratio j l (fun h' => hl (hz _ _ h' hi))⟩
  exact ⟨j,fun l _ => h.ratio j l (fun h' => he ⟨l,h'⟩)⟩

theorem finite_optima_of_real_rays {E : Set (Poly k)} (hd : (joint k).V.data.e Y ≤ 1)
    (hi : ∀ x ∈ (Y : Set (power k).X), js (origin.slot line k) x ∈ zeros E)
    (h : ∀ (σ : ℂ ≃+* ℂ) (v : Vec k), (∀ i, (v i).im = 0) → v ≠ 0 →
      (∀ p ∈ E, eval v ((leading p).map σ.toRingHom) = 0) →
        AlgebraicRay v ∧ (∀ i l, v i = 0 → v l = 0 → i = l)) :
    (optima (joint k).V.data.e (inside (Y : Set (power k).X))).Finite := by
  apply finite_optima_of_slopes hd hi
  intro σ v j hr hj he
  obtain ⟨ha,hz⟩ := h σ v hr (fun e => hj (congrFun e j)) he
  exact ha.linked j hz

theorem finite_CMs_of_different_ratios {E : Set (Poly k)}
    (h : ∀ (σ : ℂ ≃+* ℂ) (v : Vec k) (j : Fin k), (∀ i, (v i).im = 0) → v j ≠ 0 →
      (∀ p ∈ E, eval v ((leading p).map σ.toRingHom) = 0) →
      ∃ i, ∃ a : ℂ, IsAlgebraic ℚ a ∧ v j = a*v i ∧ a ≠ 1) :
    (simultaneous (zeros E)).Finite := by
  by_contra hn
  obtain ⟨σ,j,v,hr,hj,he,_,_,hh⟩ := oblique_direction hn Subset.rfl
  obtain ⟨i,a,ha,he,hne⟩ := h σ v j hr hj he
  exact hne (hh i a ha he).1
end
end ZilberPink.Legendre.RealCM
