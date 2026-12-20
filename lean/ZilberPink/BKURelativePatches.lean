import ZilberPink.HorizontalJetPatches
import ZilberPink.PointSectorExceptional

/-!
# Testing only strict defect losses relative to one input

The limit may be anywhere on the input. The sampled points
must eventually lie on its proper subvarieties of smaller defect.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set Precision
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {Y : Subvariety X}

def strictDefectLocus (V : Variation M r) (Y : Subvariety X) : Set X :=
  {x | ∃ Z : Subvariety X, x ∈ (Z : Set X) ∧ Z < Y ∧ V.data.e Z < V.data.e Y}

theorem strictDefectLocus_subset (V : Variation M r) (Y : Subvariety X) :
    V.strictDefectLocus Y ⊆ (Y : Set X) ∩ {x | V.pointOrbitRank x + 2 ≤ V.data.a (whole X)} := by
  rintro x ⟨Z,hx,hlt,he⟩
  refine ⟨hlt.le hx,?_⟩
  have hd := sdim_strictMono (M.height_lt_top (whole X)) hlt
  have ht := V.domain_mono (le_whole Y)
  have hm := (V.domain_isGreatest Z).2 ⟨x,hx,rfl⟩
  change V.data.a Z - sdim Z < V.data.a Y - sdim Y at he
  change V.pointOrbitRank x + 2 ≤ V.data.a (whole X)
  omega

def RelativeJetPatches (V : Variation M r) (Y : Subvariety X) : Prop :=
  ∀ x ∈ (Y : Set X), ∀ (I : Ultrafilter ℕ) (u : ℕ → ℕ), (I : Filter ℕ) ≤ atTop → Tendsto u (I : Filter ℕ) atTop →
    ∀ h : ℕ, ∃ (g : ℝ) (d : ℕ) (L : M.ImmersedPlot (whole X) x d) (D : V.ArithmeticPatch L), (h:ℝ) < g ∧
      ∀ y : ℕ → X, Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)) →
        (∀ᶠ a in (I : Filter ℕ), y a ∈ V.strictDefectLocus Y) → D.HasDropJetTest I u g y

/-- The limit is unrestricted in the input. The test compares the generic
orbit ranks of a proper optimum and the arithmetic component of the
representative. Either the ordinary or the arithmetic optima may be sampled. -/
def OptimumJetPatches (V : Variation M r) (Y : Subvariety X) : Prop :=
  ∀ x ∈ (Y : Set X), ∀ (I : Ultrafilter ℕ) (u : ℕ → ℕ), (I : Filter ℕ) ≤ atTop → Tendsto u (I : Filter ℕ) atTop →
    ∀ h : ℕ, ∃ (g : ℝ) (d : ℕ) (L : M.ImmersedPlot (whole X) x d) (D : V.ArithmeticPatch L), (h:ℝ) < g ∧
      ∀ (Z : ℕ → Subvariety X) (y : ℕ → X), Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)) →
        (∀ᶠ a in (I : Filter ℕ), y a ∈ (Z a : Set X) ∧ Z a < Y ∧
          (Z a ∈ optima V.data.e (inside (Y : Set X)) ∨ Z a ∈ optima V.data.e (M.arithmeticInside (Y : Set X)))) →
        D.HasRankJetTest I u g y Z

theorem RelativeJetPatches.optima (hj : V.RelativeJetPatches Y)
    (hY : Chow.DefinedOverAlgebraics M.chow (Y : Set X)) : V.OptimumJetPatches Y := by
  intro x hx I u hi hu c
  obtain ⟨g,d,L,D,hg,hD⟩ := hj x hx I u hi hu c
  refine ⟨g,d,L,D,hg,?_⟩
  intro Z y hy hz
  have he : ∀ᶠ a in (I : Filter ℕ), y a ∈ V.strictDefectLocus Y := by
    filter_upwards [hz] with a ha
    obtain ⟨hm,hlt,h⟩ := ha
    exact ⟨Z a,hm,hlt,h.elim (fun h => h.2 Y Subset.rfl hlt) (fun h => h.2 Y ⟨Subset.rfl,hY⟩ hlt)⟩
  exact (hD y hy he).rankTest (hz.mono fun _ ha => ha.1)

theorem HasDropJetPatches.relative (h : V.HasDropJetPatches (Y : Set X)) : V.RelativeJetPatches Y := by
  intro x hx I u hi hu c
  obtain ⟨g,d,L,D,hg,h⟩ := h x hx I u hi hu c
  exact ⟨g,d,L,D,hg,fun y hy hm => h y hy (hm.mono fun _ h => (V.strictDefectLocus_subset Y h).1)⟩

theorem HasPointHeightWitnesses.of_strictDefect (ha : Chow.DefinedOverAlgebraics M.chow (Y : Set X))
    (h : V.HasPointHeightWitnesses (V.strictDefectLocus Y)) : V.HasPointHeightWitnesses (Y : Set X) := by
  obtain ⟨H,hH,h⟩ := h
  let N := V.intrinsicHeight Y
  refine ⟨fun k => max N (H k),(subpower_const tendsto_id N).max hH,?_⟩
  filter_upwards [h] with k h Z hZ hk y hy hy'
  have hle : Z ≤ Y := hZ.1.1
  rcases hle.eq_or_lt with he | hlt
  · subst Z
    exact ⟨Y,hy,le_rfl,Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (le_max_left ..))⟩
  have he := hZ.2 Y ⟨Subset.rfl,ha⟩ hlt
  have hs := (V.strictDefectLocus_subset Y).trans inter_subset_left
  have ho : Z ∈ optima V.data.e (M.arithmeticInside (V.strictDefectLocus Y)) :=
    ⟨⟨fun x hx => ⟨Z,hx,hlt,he⟩,hZ.1.2⟩,fun W hW => hZ.2 W ⟨hW.1.trans hs,hW.2⟩⟩
  obtain ⟨W,hw,hd,hh⟩ := h _ ho hk _ hy hy'
  exact ⟨W,hw,hd,hh.trans (Nat.pow_le_pow_right (by decide) (le_max_right ..))⟩

end
end ZilberPink.Coordinates.Variation
