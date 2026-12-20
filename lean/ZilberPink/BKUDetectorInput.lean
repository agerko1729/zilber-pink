import ZilberPink.BKUDetectorFormat
import ZilberPink.BKUDetectorScale
import ZilberPink.BKUDetectorPowers

/-!
# A single invariant-tensor estimate at each arithmetic point

The format depends only on the rank and the Hodge indices.
The low-scale formulation allows the marking to vary with the
sample while retaining a fixed reference lattice.
-/

namespace ZilberPink.Coordinates.Variation

open Tensor.BKUDetector Filter Precision
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {A : Set X}

theorem ShortPointBits.of_format (z : X) {H : ℕ → ℕ} (hH : Subpower atTop H id)
    (h : ∀ᶠ b : ℕ in atTop, ∀ x ∈ A, let Z := M.pointsOf (fun _ => x) 0
      Z ∈ M.chartBounded b → ∃ t : V.GenericMark z Z,
        Short t.group V.testFormat.1 V.testFormat.2 (2^H b)) :
    V.ShortPointBits A := by
  refine ⟨z,V.testFormat.1,V.testFormat.2,H,hH,?_⟩
  filter_upwards [h] with b hb x hx Z hZ
  obtain ⟨t,ht⟩ := hb x hx hZ
  exact ⟨t,hasShortDetector_of_format t.polarized.basis ht⟩

theorem LowShortDetectors.of_format (I : Ultrafilter ℕ) (z : X)
    (h : ∀ (u b : ℕ → ℕ) (x : ℕ → X), Tendsto u (I : Filter ℕ) atTop → Subpower I b u →
      (∀ i, x i ∈ A ∧ M.pointsOf (fun _ => x i) 0 ∈ M.chartBounded (b i)) →
      ∀ᶠ i in (I : Filter ℕ), ∃ t : V.GenericMark z (M.pointsOf (fun _ => x i) 0),
        Short t.group V.testFormat.1 V.testFormat.2 (u i)) :
    V.LowShortDetectors A z V.testFormat.1 V.testFormat.2 I := by
  intro u b x hu hb hc
  filter_upwards [h u b x hu hb hc] with i h
  obtain ⟨t,ht⟩ := h
  exact ⟨t,hasShortDetector_of_format t.polarized.basis ht⟩

/-- The low-scale test gives a polynomial bound for actual marked heights. -/
theorem LowShortDetectors.marked_polynomial {z : X} {m k : ℕ} {I : Ultrafilter ℕ}
    (h : V.LowShortDetectors A z m k I) (hi : (I : Filter ℕ) ≤ atTop) (hw : V.weight = 0) :
    ∃ N : ℕ, ∀ (b : ℕ) (x : X), x ∈ A → M.pointsOf (fun _ => x) 0 ∈ M.chartBounded b →
      ∃ t : V.GenericMark z (M.pointsOf (fun _ => x) 0), t.height ≤ (2+b)^N := by
  obtain ⟨p,hp⟩ := h.polynomial hi
  obtain ⟨C,d,hC,hd⟩ := polynomial_height V.label m k
  obtain ⟨N,hN⟩ := Legendre.CM.absorb_constant C ((p+1)*d)
  refine ⟨N,fun b x hx hb => ?_⟩
  obtain ⟨t,ht⟩ := hp b x hx hb
  have he : HasShortDetector (pointGroup 0 V.label t.frame) m k ((2+(b:ℝ))^p) := by
    simpa only [GenericMark.group,hw] using ht
  have hm : (t.height:ℝ) ≤ C*(1+(2+(b:ℝ))^p)^d := by
    have hB : Polarized 0 V.label (V.Q z) t.frame := hw ▸ t.polarized
    simpa only [GenericMark.height,hw] using hd _ _ hB _ (by positivity) he
  have ho : 1+(2+(b:ℝ))^p ≤ (2+(b:ℝ))^(p+1) := by
    exact_mod_cast Legendre.CM.absorb_one (show 2 ≤ 2+b by omega) (le_refl ((2+b)^p))
  refine ⟨t,hN (by omega) (hm.trans ?_)⟩
  rw [Nat.cast_add,Nat.cast_ofNat,pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ho d) hC.le

end
end ZilberPink.Coordinates.Variation
