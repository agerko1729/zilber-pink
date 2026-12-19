import ZilberPink.YXGenerators
import ZilberPink.YWSegment
import ZilberPink.YHShort

/-!
# The generating alphabet for relaxed scalar log norms
-/

namespace ZilberPink.Energy.Cut

open Set MeasureTheory Hermitian

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {P : Finset ℂ} {ρ : F →* Mat r} {M : FlatMetric X ρ}
    {p : Ω} {R ε : ℝ} {S : Set F} (A : M.Grid P) (f : LogField X ρ) {e : ℝ} (he : X.base = (P : Set ℂ)ᶜ)
    (hn : P.Nonempty) (hr : ∀ p ∈ P, ‖p‖ ≤ R) (hp : 0 < ε)
    (hi : f.Bounded (core P R ε) e)

include he hn hr hp hi

theorem Access.log_estimate {u w : Ω} (h : Access X P R ε u w) {v : Vec r} (hv : v ≠ 0) :
    |f.mean (A.lift u) v - f.mean (A.lift w) v| ≤
      768 * segmentCount P.card R ε * Real.sqrt e := by
  obtain ⟨a, b, ha, hb, hc⟩ := h
  have h₁ := ha.log_estimate A f he hn hr hp hi hv
  have h₂ := hb.log_estimate A f he hn hr hp hi hv
  have h₃ := hc.log_estimate A f he hn hr hp hi hv
  have h₄ := abs_sub_le (f.mean (A.lift u) v) (f.mean (A.lift a) v) (f.mean (A.lift b) v)
  have h₅ := abs_sub_le (f.mean (A.lift u) v) (f.mean (A.lift b) v) (f.mean (A.lift w) v)
  linarith only [h₁, h₂, h₃, h₄, h₅]

theorem Generators.log_variation (h : Generators X P p R ε S) {a : F} (ha : a ∈ S)
    {v : Vec r} (hv : v ≠ 0) :
    |f.mean (A.lift p) v - f.mean (A.lift p) ((ρ a).mulVec v)| ≤
      1536 * segmentCount P.card R ε * Real.sqrt e := by
  obtain ⟨w, hs, ht⟩ := h.access a ha
  have h₁ := hs.log_estimate A f he hn hr hp hi hv
  have h₂ := ht.log_estimate A f he hn hr hp hi hv
  have hz : X.z (X.deck a p) = X.z p := congrArg Subtype.val (X.preserves a p)
  have hm := f.translated (A.lift p) (A.lift (X.deck a p)) (congrArg (FlatMetric.diskAt P) hz) a
    ((A.center _).trans (congrArg (X.deck a) (A.center p)).symm) v
  rw [hm, abs_sub_comm] at h₂
  have h₃ := abs_sub_le (f.mean (A.lift p) v) (f.mean (A.lift w) v) (f.mean (A.lift p) ((ρ a).mulVec v))
  linarith only [h₁, h₂, h₃]

theorem Generators.log_growth (h : Generators X P p R ε S) {a : F} (ha : a ∈ alphabet S) :
    Growth (f.mean (A.lift p)) (ρ a)
      (1536 * segmentCount P.card R ε * Real.sqrt e) := by
  intro v hv
  rcases ha with ha | ⟨b, hb, rfl⟩
  · have hne : v ≠ 0 := fun h' => hv (by rw [h', Matrix.mulVec_zero])
    linarith only [(abs_le.mp (h.log_variation A f he hn hr hp hi ha hne)).1]
  have ht := (abs_le.mp (h.log_variation A f he hn hr hp hi hb hv)).2
  rw [Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mulVec] at ht
  linarith only [ht]

end ZilberPink.Energy.Cut
