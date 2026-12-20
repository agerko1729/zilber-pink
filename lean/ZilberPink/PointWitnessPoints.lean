import ZilberPink.PointWitnessIsolated

/-!
# Uniform isolation by one tensor at each optimal point
-/

namespace ZilberPink.Coordinates.PointWitness

open Set
noncomputable section
variable {S : ModelObj} {r : ℕ} (V : Variation S.M r) {A : Set S.X} (hA : IsClosed A)
include hA

theorem finite_iff_isolation :
    {x | point x ∈ optima V.data.e (inside A)}.Finite ↔
      ∃ H : ℝ, ∀ x, point x ∈ optima V.data.e (inside A) → Isolated V A V.detectorFormats H x := by
  constructor
  · intro h
    have hb (x : S.X) : ∃ H, point x ∈ optima V.data.e (inside A) → Isolated V A V.detectorFormats H x := by
      by_cases hx : point x ∈ optima V.data.e (inside A)
      · obtain ⟨H,hH⟩ := exists_isolated V A hA hx
        exact ⟨H,fun _ => hH⟩
      exact ⟨0,fun he => (hx he).elim⟩
    choose f hf using hb
    obtain ⟨H,hH⟩ := (h.image f).bddAbove
    refine ⟨H,fun x hx => ?_⟩
    obtain ⟨m,k,p,v,hf',hv,hn,hi,hb⟩ := hf x hx
    exact ⟨m,k,p,v,hf',hv,hn,hi,hb.trans (hH ⟨x,hx,rfl⟩)⟩
  rintro ⟨H,hH⟩
  exact (finite_isolated V A hA V.detectorFormats H).subset fun x hx => ⟨hx.1 rfl,hH x hx⟩

omit hA

theorem embedded_iff_isolation (E : EmbeddedSystem) :
    E.optimalPoints.Finite ↔ ∃ H : ℝ, ∀ x ∈ E.optimalPoints, Isolated E.V univ E.V.detectorFormats H x := by
  have he : inside (univ : Set E.B.X) = univ := eq_univ_of_forall fun _ => subset_univ _
  simpa only [he,EmbeddedSystem.optimalPoints,mem_setOf_eq] using finite_iff_isolation E.V isClosed_univ

theorem rationalPointTest_iff_isolation : RationalPointTest ↔
    ∀ E : EmbeddedSystem, E.RationalBase → ∃ H : ℝ, ∀ x ∈ E.optimalPoints, Isolated E.V univ E.V.detectorFormats H x :=
  ⟨fun h E hE => (embedded_iff_isolation E).mp (h E hE),fun h E hE => (embedded_iff_isolation E).mpr (h E hE)⟩

end
end ZilberPink.Coordinates.PointWitness
