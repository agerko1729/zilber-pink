import ZilberPink.ZFFreeze
import ZilberPink.OptimalGraphEstimates
import ZilberPink.ArithmeticDensity
import ZilberPink.CurveOptima

/-!
# A restriction on arithmetic descent after freezing a complex fiber

The conclusion is conditional on having a full-monodromy
system of orbit dimension greater than the base dimension.
It concerns descent of the optima, independently of the
question of their finiteness.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (h : V.FullMonodromyLie hs z) (ha : sdim (whole X) < V.data.a (whole X))

include h ha in
theorem FullMonodromyLie.frozen_optimum (u : X) :
    ∃ Z ∈ optima (V.frozenPair u).data.e (inside univ), u ∈ (Z : Set X) ∧ Z ≠ whole X := by
  letI := M.t1
  let W := V.frozenPair u
  have he : W.data.e (point u) < W.data.e (whole X) := by
    change W.data.a (point u) - sdim (point u) < W.data.a (whole X) - sdim (whole X)
    rw [W.domain_point u, V.frozenPair_point u, V.frozenPair_orbit u h]
    have hpos : 0 ≤ sdim (point u) := Int.natCast_nonneg _
    omega
  have inc := sdim_strictMono hs.1
  obtain ⟨Z, ho, hu, hz⟩ := exists_optimal_above sdim W.data.e (inside univ) (sdim (whole X))
    (fun _ _ => inc.monotone (le_whole _)) (fun _ _ _ _ hh => inc hh)
    (show point u ∈ inside univ from subset_univ _)
  exact ⟨Z, ho, hu (mem_singleton u), fun hh => (hz.trans_lt he).ne (congrArg W.data.e hh)⟩

include h ha in
theorem FullMonodromyLie.exists_nonarithmetic_frozen_optimum (hM : M.StableOverAlgebraics) :
    ∃ (u : X) (Z : Subvariety X), Z ∈ optima (V.frozenPair u).data.e (inside univ) ∧
      u ∈ (Z : Set X) ∧ Z ≠ whole X ∧ ¬ Chow.DefinedOverAlgebraics M.chow (Z : Set X) := by
  obtain ⟨u, _, he⟩ := hM.exists_arithmeticClosure_eq_envelope (Z := whole X)
    (hs.2.analyticCover M.classicallyConnected)
  obtain ⟨Z, ho, hu, hn⟩ := h.frozen_optimum ha u
  refine ⟨u, Z, ho, hu, hn, fun hd => hn (le_antisymm (le_whole Z) ?_)⟩
  have hk := M.arithmeticClosure_minimal hd (singleton_subset_iff.mpr hu)
  rw [he] at hk
  exact (hM.le_envelope (whole X)).trans hk

include h ha in
theorem FullMonodromyLie.frozen_obstruction (hM : M.StableOverAlgebraics) :
    ∃ u : X, ∀ B H, ¬ (V.frozenPair u).OptimalGraphEstimates hM univ B H := by
  obtain ⟨u, Z, ho, _, _, hn⟩ := h.exists_nonarithmetic_frozen_optimum ha hM
  exact ⟨u, fun _ _ he => hn (he.defined_optimum hs ho)⟩

include h in
theorem FullMonodromyLie.frozen_numerical_curve [T1Space X] (hd : sdim (whole X) ≤ 1)
    (h₂ : 2 ≤ V.data.a (whole X)) (u : X) : point u ∈ (V.frozenPair u).data.numerical := by
  apply ((V.frozenPair u).point_numerical_iff_curve hd (hs.2.analyticCover M.classicallyConnected) u).mpr
  rw [V.frozenPair_point, V.frozenPair_orbit u h]
  omega

end ZilberPink.Coordinates.Variation
