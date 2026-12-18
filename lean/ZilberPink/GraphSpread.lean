import ZilberPink.OrbitSpread

/-!
# Arithmetic graph hypotheses when orbit dimensions vary by at most one

Use the incidence height cost on all subvarieties. No difficult
comparisons are needed under this bound. Only components pass
the test for precision, and their costs are bounded.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r) {A : Set X}

theorem componentTest_iff_maximal_of_spread (h : V.ComponentOrbitSpreadLE A 1)
    {Z : Subvariety X} (hz : Z ∈ inside A) :
    V.PassesComponentTest A Z ↔ Z ∈ maximalMembers (inside A) := by
  have inc := sdim_strictMono (M.height_lt_top (whole X))
  constructor
  · intro ht
    obtain ⟨C, hC, hc⟩ := exists_maximal_above sdim (inside A) (sdim (whole X))
      (fun Y _ => inc.monotone (le_whole Y)) (fun _ _ _ _ hp => inc hp) hz
    rcases hc.eq_or_lt with rfl | hlt
    · exact hC
    have hd := ht C hC hlt
    have hp := V.orbit_gap_le_of_componentSpread h hC.1 hc
    omega
  · exact fun hm Y hy hlt => (hm.2 Y hy.1 hlt).elim

/-- The arithmetic envelope lies in each input component containing Z.
A drop from the envelope therefore implies the component test. -/
theorem componentTest_of_envelope (hM : M.StableOverAlgebraics) (hA : Chow.DefinedOverAlgebraics M.chow A)
    {Z : Subvariety X} (hd : V.data.a Z + 2 ≤ V.data.a (hM.envelope Z)) :
    V.PassesComponentTest A Z := by
  obtain ⟨x, _⟩ := Z.isIrreducible.nonempty
  have hc := M.isClosed_of_described (Chow.described_of_definedOverAlgebraics (M.coordinates_pos x) hA)
  intro Y hy hlt
  have hm : hM.envelope Z ≤ Y := M.arithmeticClosure_minimal (hM.component_defined hc hA hy) hlt.le
  exact hd.trans (V.domain_mono hm)

/-- A finite set of arithmetic subvarieties containing all the
candidates makes both comparisons unnecessary. The cost still
controls every arithmetic subvariety of the input. -/
theorem graphEstimates_of_finite_candidates (hM : M.StableOverAlgebraics)
    (hA : Chow.DefinedOverAlgebraics M.chow A) {S : Set (Subvariety X)} (hf : S.Finite)
    (ha : ∀ Z ∈ S, Chow.DefinedOverAlgebraics M.chow (Z : Set X))
    (hk : ∀ Z ∈ inside A, V.PassesComponentTest A Z → Z ∈ S)
    (H : Subvariety X → ℕ) :
    V.GraphEstimates hM A (fun Z => Chow.heightCost M.chow (Z : Set X)) H := by
  let B := fun Z : Subvariety X => Chow.heightCost M.chow (Z : Set X)
  obtain ⟨x, _⟩ := (whole X).isIrreducible.nonempty
  have hp := M.coordinates_pos x
  refine ⟨hA, ⟨id, monotone_id, ?_⟩, ?_, ?_⟩
  · intro Z _ hd
    exact (Chow.heightCost_le_iff _ (Chow.described_of_definedOverAlgebraics hp hd) _).mp le_rfl
  · intro Z hz hn hd
    exact (hn (ha Z (hk Z hz (V.componentTest_of_envelope hM hA hd)))).elim
  · intro Z hz ht hb
    obtain ⟨b, hb'⟩ := (hf.image B).bddAbove
    have hm := hk (Z b) (hz b).1 (ht b)
    have hl : B (Z b) ≤ b := hb' (mem_image_of_mem B hm)
    have hu : b + 2 ≤ B (Z b) := hb b
    omega

theorem graphEstimates_of_componentSpread (hM : M.StableOverAlgebraics)
    (hA : Chow.DefinedOverAlgebraics M.chow A) (h : V.ComponentOrbitSpreadLE A 1)
    (H : Subvariety X → ℕ) :
    V.GraphEstimates hM A (fun Z => Chow.heightCost M.chow (Z : Set X)) H := by
  obtain ⟨hf, ha⟩ := V.finite_defined_of_componentOrbitSpread hM h hA
  rw [V.optima_eq_maximalMembers_of_componentOrbitSpread h] at hf ha
  exact V.graphEstimates_of_finite_candidates hM hA hf ha
    (fun Z hz ht => (V.componentTest_iff_maximal_of_spread h hz).mp ht) H

theorem graphEstimates_low_rank (hM : M.StableOverAlgebraics)
    (hA : Chow.DefinedOverAlgebraics M.chow A) (hr : r ≤ 3) (H : Subvariety X → ℕ) :
    V.GraphEstimates hM A (fun Z => Chow.heightCost M.chow (Z : Set X)) H :=
  V.graphEstimates_of_componentSpread hM hA
    (fun Y _ => V.orbitSpreadLE_of_domain_le (V.domain_le_one_low_rank hr Y)) H

end ZilberPink.Coordinates.Variation
