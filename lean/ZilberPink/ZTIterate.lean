import ZilberPink.ZTCompact
import ZilberPink.ZNMaximum

/-!
# Iterating a comparison along a loop
-/

namespace ZilberPink.Coordinates.TraceBound

open Set Filter PathCover FixedPart
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (hs : M.Smooth) {Y : Type*} [TopologicalSpace Y] (e : Y ≃ₜ M.Points)
    (w : Y) (a : FundamentalGroup Y w)

include hs

theorem loop_potential : ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∀ {r : ℕ} (V : Variation M r)
    (D : Pencil V.weight V.label), D.Good → ∀ v : Vec r, star v = v → v ≠ 0 →
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ,
      V.coverPotential D e ((V.loopMatrices e w (a^m)).mulVec v) (PathCover.point w) ≤ -(b^m * c) := by
  obtain ⟨K, hK, hc, hd⟩ := compact_comparison hs e w
  obtain ⟨z, hz, he⟩ := hd a
  let b := min z 1
  have hb : 0 < b := lt_min hz zero_lt_one
  refine ⟨b, hb, min_le_right .., fun {r} V D hD v hv hn => ?_⟩
  let f := fun m : ℕ => (V.loopMatrices e w (a ^ m)).mulVec v
  let u := fun m => V.coverPotential D e (z := w) (f m)
  have hr (m : ℕ) : star (f m) = f m ∧ f m ≠ 0 := by
    let G := V.arcChange e (a^m).toPath
    have h : f m = G.l.mulVec v := by rw [V.arcChange_loop]
    rw [h, G.star_mulVec_l, hv]
    exact ⟨rfl, (G⁻¹).mulVec_v_ne_zero hn⟩
  have ht (m : ℕ) : Tests (e ∘ Total.proj) (u m) :=
    ⟨V.coverPotential_neg e hD (hr m).1 (hr m).2,
      fun _ _ h₁ h₂ => V.cover_curve_comparison hD (hr m).1 (hr m).2 e h₁ h₂⟩
  have hi (m : ℕ) (q : Total w) : u (m+1) q = u m (deck a q) := by
    unfold u f
    rw [V.coverPotential_deck, Matrix.mulVec_mulVec, ← map_mul, ← pow_succ']
  obtain ⟨t, _, hm⟩ := hc.exists_isMaxOn ⟨PathCover.point w, mem_of_mem_nhds hK⟩
    (V.continuous_coverPotential e hD (hr 0).1 (hr 0).2 hs).continuousOn
  let c := -u 0 t
  have hpos : 0 < c := neg_pos.mpr ((ht 0).negative _)
  have hh (m : ℕ) : ∀ q ∈ K, u m q ≤ -(b^m * c) := by
    induction m with
    | zero =>
      intro q hq
      rw [pow_zero, one_mul, show -c = u 0 t from neg_neg _]
      exact hm hq
    | succ m ih =>
      intro q hq
      rw [hi, pow_succ', mul_assoc]
      have hp := mul_pos (pow_pos hb m) hpos
      exact (he _ (ht m) _ hp ih _ (mem_image_of_mem _ hq)).trans
        (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left ..) hp.le))
  exact ⟨c, hpos, fun m => hh m _ (mem_of_mem_nhds hK)⟩

end ZilberPink.Coordinates.TraceBound
