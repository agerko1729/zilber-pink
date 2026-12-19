import ZilberPink.HorizontalJetComparison
import ZilberPink.ABFEstimate
import ZilberPink.ABHOptima

/-!
# Descent using one order test on rank drops

The test is local at an interior limit of a sequence and
uses the chosen arithmetic patch near that limit.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set Precision
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {A : Set X}

/-- The patch and the precision may depend on the limit,
ultrafilter, scale and lower precision threshold. -/
def HasDropJetPatches (V : Variation M r) (A : Set X) : Prop :=
  ∀ x ∈ A, ∀ (I : Ultrafilter ℕ) (u : ℕ → ℕ), (I : Filter ℕ) ≤ atTop → Tendsto u (I : Filter ℕ) atTop →
    ∀ h : ℕ, ∃ (g : ℝ) (d : ℕ) (L : M.ImmersedPlot (whole X) x d) (D : V.ArithmeticPatch L), (h:ℝ) < g ∧
      ∀ y : ℕ → X, Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)) →
        (∀ᶠ a in (I : Filter ℕ), y a ∈ A) → D.HasDropJetTest I u g y

theorem HasDropJetPatches.mono (h : V.HasDropJetPatches A) {D : Set X} (hd : D ⊆ A) :
    V.HasDropJetPatches D := by
  intro x hx I u hi hu c
  obtain ⟨g,d,L,F,hg,h⟩ := h x (hd hx) I u hi hu c
  exact ⟨g,d,L,F,hg,fun y hy hm => h y hy (hm.mono fun _ h => hd h)⟩

/-- Mean orders alone suffice for the local tests. -/
theorem dropJetPatches_of_mean (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (h : ∀ x ∈ A, ∀ (I : Ultrafilter ℕ) (u : ℕ → ℕ), (I : Filter ℕ) ≤ atTop → Tendsto u (I : Filter ℕ) atTop →
      ∀ h : ℕ, ∃ (g : ℝ) (d : ℕ) (L : M.ImmersedPlot (whole X) x d) (D : V.ArithmeticPatch L), (h:ℝ) < g ∧
        ∀ y : ℕ → X, Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)) →
          (∀ᶠ a in (I : Filter ℕ), y a ∈ A) → D.HasJetBounds I u g y) : V.HasDropJetPatches A := by
  intro x hx I u hi hu c
  obtain ⟨g,d,L,D,hg,h⟩ := h x hx I u hi hu c
  exact ⟨g,d,L,D,hg,fun y hy hm => (h y hy hm).dropJetTest hs hM ⟨(Nat.cast_nonneg _).trans hg.le,hu⟩ hy⟩

theorem JetEstimates.hasDropJetPatches (h : V.JetEstimates) (hs : M.Smooth) (hM : M.StableOverAlgebraics) :
    V.HasDropJetPatches univ := by
  apply dropJetPatches_of_mean hs hM
  intro x _ I u hi hu c
  obtain ⟨d,L,D,hD⟩ := h.patch x
  obtain ⟨g,hg,_,h⟩ := hD I u hi hu c
  exact ⟨g,d,L,D,hg,fun y hy _ => h y hy⟩

variable (hj : V.HasDropJetPatches A) (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (hA : Chow.DefinedOverAlgebraics M.chow A)
include hj hs hM hA

theorem HasDropJetPatches.mem_arithmetic_limit {Z : Subvariety X} (hz : (Z : Set X) ⊆ A)
    {x : X} (hx : x ∈ (Z : Set X)) :
    M.point x ∈ closure {t | ∃ Y ∈ M.arithmeticInside A, M.value t ∈ (Y : Set X) ∧ V.data.e Y ≤ V.data.e Z} := by
  let I : Ultrafilter ℕ := Ultrafilter.of atTop
  have hi : (I : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hu : Tendsto id (I : Filter ℕ) atTop := tendsto_id.mono_left hi
  obtain ⟨g,d,L,D,hg,h⟩ := hj x (hz hx) I id hi hu (5*(2+(n+r*r)))
  obtain ⟨t,Y,ht,_,he,_⟩ := D.exists_jet_comparison (b := fun _ => x) (Z := fun _ => Z) hs hM hA
    ⟨le_rfl,hu⟩ ((Nat.cast_nonneg _).trans_lt hg) hg.le tendsto_const_nhds
    (.of_forall fun _ => ⟨hx,hz⟩) (fun C => hu.eventually (eventually_ge_atTop (C*V.intrinsicHeight Z))) h
  apply mem_closure_iff_nhds.mpr
  intro U hU
  obtain ⟨a,ha,hm,hy,hr⟩ := ((ht.eventually hU).and he).exists
  exact ⟨M.point (t a),ha,Y a,hy,hm,hr⟩

theorem HasDropJetPatches.optima_eq_arithmetic (hf : (optima V.data.e (M.arithmeticInside A)).Finite) :
    optima V.data.e (inside A) = optima V.data.e (M.arithmeticInside A) := by
  apply V.optima_eq_arithmetic_of_dominates
  intro Z hz
  obtain ⟨Y,hy,hzy,he⟩ := V.arithmetic_dominates_of_limits hf (fun _ hx => hj.mem_arithmetic_limit hs hM hA hz hx)
  exact ⟨Y,hy.1,hzy,he⟩

end ZilberPink.Coordinates.Variation
