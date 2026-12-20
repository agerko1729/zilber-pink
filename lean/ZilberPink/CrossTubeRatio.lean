import ZilberPink.CrossTubeNormalize
import ZilberPink.StrataTubeScalar

/-!
# A countable exceptional set of cross ratios

Infinity is the fourth point. Any ordering of the three
finite punctures can be used. The same exception set works
for arbitrarily many additional normalized algebraic punctures.
-/

namespace ZilberPink.Coordinates.AffineLine

open Set
noncomputable section

theorem fullMatches_one_parameter :
    ∃ S : Set ℂ, S.Countable ∧ (∀ t ∈ S, ¬ IsAlgebraic ℚ t) ∧ ∀ (P : Finset ℂ) (u v t : ℂ),
      u ≠ v → (∀ z ∈ P, z ≠ t → IsAlgebraic ℚ ((z-u)/(v-u))) →
        (t-u)/(v-u) ∉ S → FullMatches P := by
  obtain ⟨S,hS,hs⟩ := TubeModel.countable_one_parameter
  refine ⟨S \ {t | IsAlgebraic ℚ t},hS.mono (fun _ ht => ht.1),fun _ ht => ht.2,fun P u v t huv ha ht => ?_⟩
  by_cases hm : t ∈ P
  swap
  · exact fullMatches_of_normalized_algebraic huv fun z hz => ha z hz (fun he => hm (he ▸ hz))
  by_cases he : IsAlgebraic ℚ ((t-u)/(v-u))
  · apply fullMatches_of_normalized_algebraic huv
    intro z hz
    by_cases hg : z = t
    · exact hg.symm ▸ he
    exact ha z hz hg
  apply (fullMatches_iff_normalized P huv).mpr
  apply fullMatches_of_not_exceptional
  refine hs _ _ (Finset.mem_image.mpr ⟨t,hm,rfl⟩) ?_ (fun hg => ht ⟨hg,he⟩)
  intro z hz hn
  obtain ⟨a,ha',rfl⟩ := Finset.mem_image.mp hz
  exact ha a ha' (fun h => hn (by rw [h]))

theorem fullMatches_three :
    ∃ S : Set ℂ, S.Countable ∧ (∀ t ∈ S, ¬ IsAlgebraic ℚ t) ∧ ∀ u v t : ℂ, u ≠ v →
      (t-u)/(v-u) ∉ S → FullMatches {u,v,t} := by
  obtain ⟨S,hS,ha,hs⟩ := fullMatches_one_parameter
  refine ⟨S,hS,ha,fun u v t huv ht => hs {u,v,t} u v t huv ?_ ht⟩
  intro z hz hn
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | he
  · simp [isAlgebraic_zero]
  · simp [sub_ne_zero.mpr huv.symm,isAlgebraic_one]
  exact (hn he).elim

end
end ZilberPink.Coordinates.AffineLine
