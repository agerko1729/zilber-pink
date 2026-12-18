import ZilberPink.HodgeLocus

/-!
# Testing the transported locus in a fixed marking

On an overlap the transition preserves the integral lattice and the
pairing. Composing with a witnessing change of marking therefore
tests containment in the same reference group.
-/

namespace ZilberPink.Coordinates

open Set

variable {r : ℕ}

namespace RationalChange

private theorem entries_mul {R : Type*} [CommRing R] (φ : R →+* ℂ) {A B : Mat r}
    (hA : ∀ i j, ∃ x, φ x = A i j) (hB : ∀ i j, ∃ x, φ x = B i j) :
    ∀ i j, ∃ x, φ x = (A * B) i j := by
  choose a ha using hA
  choose b hb using hB
  intro i j
  exact ⟨∑ k, a i k * b k j, by simp only [map_sum, map_mul, ha, hb, Matrix.mul_apply]⟩

/-- Apply `f` first, then `e`. -/
noncomputable def comp (e f : RationalChange r) : RationalChange r where
  l := e.l * f.l
  v := f.v * e.v
  lv := by rw [mul_assoc, ← mul_assoc f.l, f.lv, one_mul, e.lv]
  vl := by rw [mul_assoc, ← mul_assoc e.v, e.vl, one_mul, f.vl]
  l_rat := entries_mul (algebraMap ℚ ℂ) e.l_rat f.l_rat
  v_rat := entries_mul (algebraMap ℚ ℂ) f.v_rat e.v_rat

theorem integral_comp {e f : RationalChange r} (he : e.integral) (hf : f.integral) :
    (e.comp f).integral :=
  ⟨entries_mul (Int.castRingHom ℂ) he.1 hf.1, entries_mul (Int.castRingHom ℂ) hf.2 he.2⟩

theorem comp_act (e f : RationalChange r) (T : Mat r) :
    (e.comp f).act T = e.act (f.act T) := by
  simp only [comp, act, mul_assoc]

end RationalChange

namespace Variation

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r) {i j x : X}

theorem transition_integral (hi : x ∈ V.patch i) (hj : x ∈ V.patch j) :
    (V.transition hi hj).integral :=
  ⟨fun k l => ⟨V.change i j x k l, rfl⟩, fun k l => ⟨V.change j i x k l, rfl⟩⟩

/-- Any marking containing the point may serve as the source of the
integral isometry in the definition of the transported locus. -/
theorem mem_transported_iff {G : Set (Mat r)} (hj : x ∈ V.patch j) :
    x ∈ V.transported i G ↔ ∃ e : RationalChange r, e.integral ∧
      (∀ v u, pairing (V.Q i) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q j) v u) ∧
      MapsTo e.act (V.markedGroup j x) G := by
  constructor
  · rintro ⟨l, hl, e, he, hQ, hG⟩
    let f := V.transition hl hj
    refine ⟨e.comp f, RationalChange.integral_comp he (V.transition_integral hl hj), ?_, ?_⟩
    · intro v u
      change pairing (V.Q i) ((e.l * f.l).mulVec v) ((e.l * f.l).mulVec u) = _
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQ]
      exact V.isometry l j x hl hj v u
    · intro T hT
      rw [e.comp_act]
      exact hG (f.maps_group (V.compatibility l j x hl hj) hT)
  · exact fun h => ⟨j, hj, h⟩

end Variation
end ZilberPink.Coordinates
