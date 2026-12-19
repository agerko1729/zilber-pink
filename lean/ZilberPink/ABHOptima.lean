import ZilberPink.ABHAction
import ZilberPink.ABHClosed
import ZilberPink.AAWInputs

/-!
# Descent by finiteness among arithmetic competitors

At every point of an arbitrary subvariety, the displacement
condition supplies arithmetic competitors arbitrarily close
with no greater defect. A finite family of relative optima
then gives one global enlargement. No closedness of a
transported locus is required in this implication.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {A : Set X} (hp : V.HasDisplacedPatches A)
    (hs : M.Smooth) (hM : M.StableOverAlgebraics) (hA : Chow.DefinedOverAlgebraics M.chow A)

include hp hs hM hA

theorem HasDisplacedPatches.mem_arithmetic_limit {Z : Subvariety X} (hz : (Z : Set X) ⊆ A)
    {x : X} (hx : x ∈ (Z : Set X)) :
    M.point x ∈ closure {t | ∃ Y ∈ M.arithmeticInside A, M.value t ∈ (Y : Set X) ∧ V.data.e Y ≤ V.data.e Z} := by
  obtain ⟨d,L,D,hD⟩ := hp x (hz hx)
  let I : Ultrafilter ℕ := Ultrafilter.of atTop
  have hi : (I : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hu : Tendsto id (I : Filter ℕ) atTop := tendsto_id.mono_left hi
  obtain ⟨g,hg,hl⟩ := hD I id hi hu ((5*(2+(n+r*r+r*r)) : ℕ) : ℝ)
  obtain ⟨t,ht,he⟩ := D.approximates_by_arithmetic hs hM hA hz hx hu hg hl
  apply mem_closure_iff_nhds.mpr
  intro U hU
  obtain ⟨a,ha,Y,hm,hsub,hdef,hr⟩ := ((ht.eventually hU).and he).exists
  exact ⟨M.point (t a),ha,Y,⟨hsub,hdef⟩,hm,hr⟩

theorem HasDisplacedPatches.optima_eq_arithmetic (hf : (optima V.data.e (M.arithmeticInside A)).Finite) :
    optima V.data.e (inside A) = optima V.data.e (M.arithmeticInside A) := by
  apply V.optima_eq_arithmetic_of_dominates
  intro Z hz
  obtain ⟨Y,hy,hzy,he⟩ := V.arithmetic_dominates_of_limits hf
    (fun _ hx => hp.mem_arithmetic_limit hs hM hA hz hx)
  exact ⟨Y,hy.1,hzy,he⟩

theorem HasDisplacedPatches.arithmetic_finite_iff :
    (optima V.data.e (M.arithmeticInside A)).Finite ↔
      (optima V.data.e (inside A)).Finite ∧
        ∀ Z ∈ optima V.data.e (inside A), Chow.DefinedOverAlgebraics M.chow (Z : Set X) := by
  constructor
  · intro hf
    rw [hp.optima_eq_arithmetic hs hM hA hf]
    exact ⟨hf,fun _ h => h.1.2⟩
  rintro ⟨hf,hd⟩
  have hi := sdim_strictMono hs.1
  have he : optima V.data.e (inside A) = optima V.data.e (M.arithmeticInside A) := by
    apply V.optima_eq_arithmetic_of_dominates
    intro Z hz
    obtain ⟨Y,hy,hzy,hr⟩ := exists_optimal_above sdim V.data.e (inside A) (sdim (whole X))
      (fun _ _ => hi.monotone (le_whole _)) (fun _ _ _ _ h => hi h) hz
    exact ⟨Y,⟨hy.1,hd _ hy⟩,hzy,hr⟩
  exact he ▸ hf

end ZilberPink.Coordinates.Variation
