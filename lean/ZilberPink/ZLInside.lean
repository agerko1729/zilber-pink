import ZilberPink.ZLBase

/-!
# The exact base component stays in the arithmetic input
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision Separation

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {j : Fin n}
    {Z : ℕ → Subvariety X} {x : ℕ → X} (B : BaseLocus (M := M) L u j Z x)

theorem BaseLocus.inside_of_defined (h : M.BaseSamples L u g j Z x) (hu : Tendsto u (L : Filter ℕ) atTop)
    {A : Set X} (hA : Chow.DefinedOverAlgebraics M.chow A)
    (hx : ∀ᶠ a in (L : Filter ℕ), x a ∈ A) : ∀ᶠ a in (L : Filter ℕ), B.Y a ∈ inside A := by
  have hc := M.isClosed_of_described (Chow.described_of_definedOverAlgebraics (M.coordinates_pos (x 0)) hA)
  obtain ⟨E,hE,hdef⟩ := hA
  change Finset (JetRing n) at E
  have hf (q) (hq : q ∈ E) : ∀ᶠ a in (L : Filter ℕ), ∀ y ∈ (B.Y a : Set X),
      M.rep y j ≠ 0 → eval (M.rep y) q = 0 := by
    obtain ⟨⟨d,hd⟩,ha⟩ := hE q hq
    have he : ∀ᶠ a in (L : Filter ℕ), eval (M.chart j (x a)) q = 0 := by
      filter_upwards [hx,h.mem] with a hx' ha'
      rw [hdef] at hx'
      exact (M.chart_zero_homogeneous hd ha'.2).mpr (hx'.2 q hq)
    have ht := B.vanishes h hu (lowHeight_const hu ha) he
    exact ht.mono fun _ h' y hy hyj => (M.chart_zero_homogeneous hd hyj).mp (h' y hy hyj)
  filter_upwards [(eventually_all_finset E).mpr hf,h.mem,B.contains] with a ha hh hl
  refine M.subset_closed_of_near hc (hl hh.1) ⟨j,hh.2,univ,univ_mem,fun y hy _ hY => ?_⟩
  rw [hdef]
  exact ⟨mem_univ _,fun q hq => ha q hq y hY hy⟩

end ZilberPink.Coordinates.ProjectiveModel
