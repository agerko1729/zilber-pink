import ZilberPink.ABOLift

/-!
# Covered samples in a single sector

A finite cover need only work on the sampled points
along the ultrafilter. The reference point is arbitrary.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ}
    {M : ProjectiveModel X n}

theorem BoundaryChart.exists_sector (D : M.BoundaryChart) (hs : M.Smooth)
    (hM : M.StableOverAlgebraics) (x : X) :
    ∃ (S : HolomorphicSector M x D.K D.k) (R : ℝ) (b : ℕ), 0 ≤ R ∧
      ∀ y ∈ D.covered, ∃ (p : D.K) (z : Vec D.k) (γ : Path (M.point y) (M.point x)),
        S.lift (p,z) = ⟨M.point y,.mk γ.symm⟩ ∧ (∀ i, 1 ≤ (z i).im) ∧
          ∀ u ≥ b, M.SectorDecay u R 1 y z := by
  obtain ⟨S,hS⟩ := D.exists_lift hs x
  obtain ⟨R,b,hR,hb⟩ := D.sectorDecay hM
  refine ⟨S,R,b,hR,fun y hy => ?_⟩
  obtain ⟨p,z,γ,hγ,hz,hr,he⟩ := D.covered_lift hS hy
  exact ⟨p,z,γ,hγ,hz,fun u hu => hb u hu p z y hz hr hy.1 he⟩

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {y : ℕ → X} {C : Finset M.BoundaryChart}

theorem exists_sector_samples (hs : M.Smooth) (hM : M.StableOverAlgebraics) (x : X)
    (hu : Tendsto u (I : Filter ℕ) atTop)
    (hc : ∀ᶠ a in (I : Filter ℕ), ∃ D ∈ C, y a ∈ D.covered) :
    ∃ D ∈ C, ∃ (S : HolomorphicSector M x D.K D.k) (R : ℝ) (p : ℕ → D.K) (z : ℕ → Vec D.k)
      (γ : ∀ a, Path (M.point (y a)) (M.point x)), 0 ≤ R ∧
        ∀ᶠ a in (I : Filter ℕ), y a ∈ D.covered ∧ S.lift (p a,z a) = ⟨M.point (y a),.mk (γ a).symm⟩ ∧
          (∀ i, 1 ≤ (z a i).im) ∧ M.SectorDecay (u a) R 1 (y a) (z a) := by
  classical
  have he : ∀ᶠ a in (I : Filter ℕ), ∃ D : C, y a ∈ D.val.covered := by
    filter_upwards [hc] with a ha
    obtain ⟨D,hD,hy⟩ := ha
    exact ⟨⟨D,hD⟩,hy⟩
  obtain ⟨⟨D,hD⟩,hy⟩ := Ultrafilter.eventually_exists_iff.mp he
  obtain ⟨S,R,b,hR,hl⟩ := D.exists_sector hs hM x
  letI := M.pathConnected_points
  have ha (a : ℕ) : ∃ (p : D.K) (z : Vec D.k) (γ : Path (M.point (y a)) (M.point x)),
      y a ∈ D.covered → S.lift (p,z) = ⟨M.point (y a),.mk γ.symm⟩ ∧
      (∀ i, 1 ≤ (z i).im) ∧ ∀ t ≥ b, M.SectorDecay t R 1 (y a) z := by
    by_cases h : y a ∈ D.covered
    · obtain ⟨p,z,γ,he⟩ := hl _ h
      exact ⟨p,z,γ,fun _ => he⟩
    exact ⟨⟨D.nonempty_K.choose,D.nonempty_K.choose_spec⟩,0,PathConnectedSpace.somePath _ _,
      fun he => (h he).elim⟩
  choose p z γ h using ha
  refine ⟨D,hD,S,R,p,z,γ,hR,?_⟩
  filter_upwards [hy,hu.eventually (eventually_ge_atTop b)] with a ha hb
  obtain ⟨he,hz,ht⟩ := h a ha
  exact ⟨ha,he,hz,ht _ hb⟩

end
end ZilberPink.Coordinates.ProjectiveModel
