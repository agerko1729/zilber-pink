import ZilberPink.HorizontalJetPatches

/-!
# A single scale at each point for descent

Finiteness of the arithmetic optima is a separate
issue. Once it holds, domination near a given point
requires just one divergent scale and one precision.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set Precision
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {A : Set X}

def HasDescentJets (V : Variation M r) (A : Set X) : Prop :=
  ∀ x ∈ A, ∃ (I : Ultrafilter ℕ) (u : ℕ → ℕ) (g : ℝ) (d : ℕ)
    (L : M.ImmersedPlot (whole X) x d) (D : V.ArithmeticPatch L),
    Tendsto u (I : Filter ℕ) atTop ∧ ((5*(2+(n+r*r)) : ℕ):ℝ) < g ∧
      ∀ y : ℕ → X, Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)) →
        (∀ᶠ a in (I : Filter ℕ), y a ∈ A) → D.HasDropJetTest I u g y

theorem HasDropJetPatches.descentJets (hj : V.HasDropJetPatches A) : V.HasDescentJets A := by
  intro x hx
  let I : Ultrafilter ℕ := Ultrafilter.of atTop
  have hi : (I : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hu : Tendsto id (I : Filter ℕ) atTop := tendsto_id.mono_left hi
  obtain ⟨g,d,L,D,hg,h⟩ := hj x hx I id hi hu (5*(2+(n+r*r)))
  exact ⟨I,id,g,d,L,D,hu,hg,h⟩

variable (hj : V.HasDescentJets A) (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (hA : Chow.DefinedOverAlgebraics M.chow A)
include hj hs hM hA

theorem HasDescentJets.mem_arithmetic_limit {Z : Subvariety X} (hz : (Z : Set X) ⊆ A)
    {x : X} (hx : x ∈ (Z : Set X)) :
    M.point x ∈ closure {t | ∃ Y ∈ M.arithmeticInside A, M.value t ∈ (Y : Set X) ∧ V.data.e Y ≤ V.data.e Z} := by
  obtain ⟨I,u,g,d,L,D,hu,hg,h⟩ := hj x (hz hx)
  obtain ⟨t,Y,ht,_,he,_⟩ := D.exists_jet_comparison (b := fun _ => x) (Z := fun _ => Z) hs hM hA
    ⟨le_rfl,hu⟩ ((Nat.cast_nonneg _).trans_lt hg) hg.le tendsto_const_nhds
    (.of_forall fun _ => ⟨hx,hz⟩) (fun C => hu.eventually (eventually_ge_atTop (C*V.intrinsicHeight Z))) h
  apply mem_closure_iff_nhds.mpr
  intro U hU
  obtain ⟨a,ha,hm,hy,hr⟩ := ((ht.eventually hU).and he).exists
  exact ⟨M.point (t a),ha,Y a,hy,hm,hr⟩

theorem HasDescentJets.optima_eq_arithmetic (hf : (optima V.data.e (M.arithmeticInside A)).Finite) :
    optima V.data.e (inside A) = optima V.data.e (M.arithmeticInside A) := by
  apply V.optima_eq_arithmetic_of_dominates
  intro Z hz
  obtain ⟨Y,hy,hzy,he⟩ := V.arithmetic_dominates_of_limits hf (fun _ hx => hj.mem_arithmetic_limit hs hM hA hz hx)
  exact ⟨Y,hy.1,hzy,he⟩

end ZilberPink.Coordinates.Variation
