import ZilberPink.ComparisonOrbitGraph
import ZilberPink.ComparisonOrbitHecke
import ZilberPink.ComparisonCostElliptic

/-!
# Uniform transcendental isogeny indices at arithmetic points

The constant depends on the two complex graphs, independently
of the degree and height of the arithmetic base point.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates CM CM.HeckeDegree MvPolynomial ArithmeticOrbit
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {f g : X → ℂ}

theorem transcendental_index_at_algebraic
    (hf : IsClosed (M.scalarGraph f)) (hg : IsClosed (M.scalarGraph g)) :
    ∃ N : ℕ, ∀ x, M.AlgebraicPoint x → ∀ {u v : ℂ},
      jInvariant u = f x → jInvariant v = g x → (¬ IsAlgebraic ℚ u ∨ ¬ IsAlgebraic ℚ v) →
        matchIndex u v ≤ N := by
  let F := fun x => ![f x,g x]
  have hF (i : Fin 2) : IsClosed (M.scalarGraph (fun x => F x i)) := by
    fin_cases i
    · exact hf
    exact hg
  obtain ⟨N,hN⟩ := degree_at_algebraic hF
  refine ⟨N,fun x hx {u v} hu hv ht => ?_⟩
  by_cases hn : 0 < matchIndex u v
  swap
  · omega
  obtain ⟨t,ht',he⟩ := sheet_of_index_pos hn
  have h := sheet_correspondence hn ht'
  rw [he] at h
  obtain ⟨p,y,hp,hy⟩ := exists_orbit_equation hn h
  have hb := hN x hx
  change DegreeBound ![f x,g x] N at hb
  rw [← hu,← hv] at hb
  obtain ⟨q,hq,ho,hy⟩ := hb p y hp hy
  exact (index_le_orbit_degree ht (fun e => hy (by rw [e,map_zero])) ho).trans hq

theorem transcendental_index_of_closed_graphs (hM : M.StableOverAlgebraics)
    (hf : IsClosed (M.scalarGraph f)) (hg : IsClosed (M.scalarGraph g)) :
    ∃ N : ℕ, ∀ x, Chow.DefinedOverAlgebraics M.chow {x} → ∀ {u v : ℂ},
      jInvariant u = f x → jInvariant v = g x → (¬ IsAlgebraic ℚ u ∨ ¬ IsAlgebraic ℚ v) →
        matchIndex u v ≤ N := by
  obtain ⟨N,hN⟩ := transcendental_index_at_algebraic hf hg
  exact ⟨N,fun x hx => @hN x (point_algebraic hM hx)⟩

theorem invariant_algebraic {u : ℂ} (hu : IsAlgebraic ℚ u) : IsAlgebraic ℚ (jInvariant u) := by
  apply algebraic_of_finite_orbit
  apply (Set.finite_singleton (jInvariant u)).subset
  rintro _ ⟨σ,rfl⟩
  change σ.toRingEquiv (jInvariant u) = jInvariant u
  rw [map_jInvariant]
  exact congrArg _ (ArithmeticAut.fix σ hu)

theorem trans_match_at_algebraic
    (hf : IsClosed (M.scalarGraph f)) (hg : IsClosed (M.scalarGraph g)) :
    ∃ N : ℕ, ∀ x, M.AlgebraicPoint x →
      (¬ IsAlgebraic ℚ (f x) ∨ ¬ IsAlgebraic ℚ (g x)) →
      ∀ {z w : ℂ}, 0 < z.im → 0 < w.im → Delta.J z + 768 = f x → Delta.J w + 768 = g x →
        Factors.Related z w → BoundedMatch z w N := by
  obtain ⟨N,hN⟩ := transcendental_index_at_algebraic hf hg
  refine ⟨N,fun x hx ht {z w} hz hw he he' hr => ?_⟩
  obtain ⟨u,hu,hu',hu''⟩ := exists_jInvariant (f x)
  obtain ⟨v,hv,hv',hv''⟩ := exists_jInvariant (g x)
  have hu₀ : u ∉ twice := by simp [twice,hu,hu']
  have hv₀ : v ∉ twice := by simp [twice,hv,hv']
  obtain ⟨_,k,hk,_,h⟩ := exists_boundedMatch hz hw hr
  have hc := (correspondence_iff_matches hk hz hw).mpr h
  rw [he,he',← hu'',← hv''] at hc
  have hp := (periodMatch_iff_correspondence hu₀ hv₀).mpr ⟨k,hk,hc⟩
  obtain ⟨hm,hh⟩ := matchIndex_spec hu₀ hv₀ hp
  rw [hu'',hv'',← he,← he'] at hh
  refine ⟨_,hm,hN x hx hu'' hv'' ?_,(correspondence_iff_matches hm hz hw).mp hh⟩
  rw [← hu'',← hv''] at ht
  exact ht.imp (fun h => mt invariant_algebraic h) (fun h => mt invariant_algebraic h)

theorem trans_match (hM : M.StableOverAlgebraics)
    (hf : IsClosed (M.scalarGraph f)) (hg : IsClosed (M.scalarGraph g)) :
    ∃ N : ℕ, ∀ x, Chow.DefinedOverAlgebraics M.chow {x} →
      (¬ IsAlgebraic ℚ (f x) ∨ ¬ IsAlgebraic ℚ (g x)) →
      ∀ {z w : ℂ}, 0 < z.im → 0 < w.im → Delta.J z + 768 = f x → Delta.J w + 768 = g x →
        Factors.Related z w → BoundedMatch z w N := by
  obtain ⟨N,hN⟩ := trans_match_at_algebraic hf hg
  exact ⟨N,fun x hx => hN x (point_algebraic hM hx)⟩

end
end ZilberPink.Legendre.IsogenyHeight
