import ZilberPink.AAFTrace
import ZilberPink.AAFSquare
import ZilberPink.MLSmooth

/-!
# The pointed trace system on the original base

Hold the first coordinate fixed and move the second.
Its loop action is left multiplication in the span.
-/

namespace ZilberPink.Coordinates.Variation.SquareSpan

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {z : X} {hs : M.Smooth} (D : V.SquareSpan z hs)

noncomputable def pointed : Variation M D.s := D.sub.variation.pullback (M.regular_mk_left M z)

variable (γ : Path (M.point z) (M.point z))

theorem pointed_loop {T : Mat r} (ht : T ∈ V.loopSpan z) :
    (D.pointed.transportChange γ).l.mulVec (D.encode T) = D.encode ((V.transportChange γ).l * T) := by
  rw [pointed, pullback_transportChange]
  exact D.transport_right γ ht

theorem pointed_seed : (D.pointed.transportChange γ).l.mulVec D.seed = D.encode (V.transportChange γ).l := by
  rw [seed, D.pointed_loop γ (V.loopSpan_one z), mul_one]

theorem pointed_value :
    D.readTrace ((D.pointed.transportChange γ).l.mulVec D.seed) = (V.transportChange γ).l.trace := by
  rw [D.pointed_seed, D.read_encode (V.loop_mem_span z γ)]

theorem span_pointed :
    Submodule.span ℂ (range fun γ : Path (M.point z) (M.point z) =>
      (D.pointed.transportChange γ).l.mulVec D.seed) = ⊤ := by
  let S := Submodule.span ℂ (range fun γ : Path (M.point z) (M.point z) =>
    (D.pointed.transportChange γ).l.mulVec D.seed)
  have h : V.loopSpan z ≤ S.comap D.encode := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨δ, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨δ, D.pointed_seed δ⟩
  apply top_unique
  intro v _
  obtain ⟨T, ht, rfl⟩ := D.encode_surj v
  exact h ht

theorem pointed_observable (v : Vec D.s)
    (h : ∀ γ : Path (M.point z) (M.point z), D.readTrace ((D.pointed.transportChange γ).l.mulVec v) = 0) :
    v = 0 := by
  obtain ⟨T, ht, rfl⟩ := D.encode_surj v
  have he : T = 0 := by
    refine V.monodromy_trace_separates hs z ht ?_
    rintro _ ⟨δ, rfl⟩
    rw [Matrix.trace_mul_comm, ← D.read_encode (V.loopSpan_mul z (V.loop_mem_span z δ) ht),
      ← D.pointed_loop δ ht]
    exact h δ
  rw [he, map_zero]

end ZilberPink.Coordinates.Variation.SquareSpan
