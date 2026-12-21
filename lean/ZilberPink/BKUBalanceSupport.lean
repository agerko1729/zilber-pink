import ZilberPink.BKUBalanceRank

/-!
# Where a large orbit loss can escape arithmetic defect detection

The rank loss remaining after projection must exceed the
positive dimension of the point's own arithmetic envelope.
Outside that support the point's own envelope already supplies
a strict arithmetic defect drop.
-/

namespace ZilberPink.Coordinates.Variation

open Set
noncomputable section
variable {B : ModelObj} {r s : ℕ} (V : Variation B.M r) (U : Variation B.M s)
    (hb : B.M.StableOverAlgebraics)

def relativeSupport (Y : Subvariety B.X) : Set B.X :=
  {x ∈ (Y : Set B.X) | 0 < sdim (hb.envelope (ZilberPink.point x)) ∧
    sdim (hb.envelope (ZilberPink.point x)) <
      V.relativeOrbitRank (B := B) U Y - V.relativeOrbitRank (B := B) U (ZilberPink.point x)}

variable {V U} {Y : Subvariety B.X} {x : B.X}

theorem dimension_pos_of_not_defined (hn : ¬ Chow.DefinedOverAlgebraics B.M.chow {x}) :
    0 < sdim (hb.envelope (ZilberPink.point x)) := by
  have hlt : ZilberPink.point x < hb.envelope (ZilberPink.point x) :=
    lt_of_le_of_ne (hb.le_envelope _) fun he => hn ((hb.envelope_eq_iff _).mp he.symm)
  exact (B.point_dim x) ▸ sdim_strictMono B.smooth.1 hlt

/-- If the missing rank loss is at most the dimension of the
point's envelope, the represented system alone already detects
a strict arithmetic defect drop on that envelope. -/
theorem ArithmeticSpecials.defect_drop_of_relative_loss (hu : U.ArithmeticSpecials (B := B))
    (hd : V.pointOrbitRank x + sdim (hb.envelope Y) < V.data.a Y)
    (hl : V.relativeOrbitRank (B := B) U Y - V.relativeOrbitRank (B := B) U (ZilberPink.point x) ≤
      sdim (hb.envelope (ZilberPink.point x))) :
    U.data.e (hb.envelope (ZilberPink.point x)) < U.data.e (hb.envelope Y) := by
  unfold relativeOrbitRank at hl
  rw [V.domain_point] at hl
  simp only [source_defect_sdim, hu.domain_envelope hb]
  omega

namespace LocalHodgeRepresentation

variable (h : V.LocalHodgeRepresentation U) (hu : U.ArithmeticSpecials (B := B))

include h hu in
theorem defect_drop_off_relativeSupport (hx : x ∈ (Y : Set B.X))
    (hd : V.pointOrbitRank x + sdim (hb.envelope Y) < V.data.a Y)
    (ho : x ∉ V.relativeSupport U hb Y) :
    V.data.e (hb.envelope (ZilberPink.point x)) < V.data.e (hb.envelope Y) := by
  by_cases ha : Chow.DefinedOverAlgebraics B.M.chow {x}
  · have hy := V.domain_mono (hb.le_envelope Y)
    rw [(hb.envelope_eq_iff (ZilberPink.point x)).mpr ha,V.source_defect_point,source_defect_sdim]
    omega
  have ht := hu.defect_drop_of_relative_loss hb hd
    (le_of_not_gt fun he => ho ⟨hx, dimension_pos_of_not_defined hb ha, he⟩)
  have hl := h.relativeOrbitRank_mono (B := B) (hb.envelope_le (hb.envelope_defined Y)
    (show ZilberPink.point x ≤ hb.envelope Y from singleton_subset_iff.mpr (hb.le_envelope Y hx)))
  unfold relativeOrbitRank at hl
  simp only [source_defect_sdim] at ht ⊢
  omega

include h hu in
theorem residual_subset_relativeSupport (Y : Subvariety B.X) :
    V.residualDrops hb Y ⊆ V.relativeSupport U hb Y := by
  intro x hx
  have hf := V.residual_gain hb Y hx
  have hg := h.gain_difference_le hb hu (show ZilberPink.point x ≤ Y from singleton_subset_iff.mpr hx.1)
  exact ⟨hx.1, dimension_pos_of_not_defined hb (V.residual_not_defined hb Y hx), by omega⟩

include h in
theorem relativeSupport_empty (hr : V.relativeOrbitRank (B := B) U Y ≤ 1) :
    V.relativeSupport U hb Y = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro x ⟨_, hp, hh⟩
  have h₀ := h.relativeOrbitRank_nonneg (B := B) (ZilberPink.point x)
  omega

include h hu in
theorem residual_empty_of_relative_one (hr : V.relativeOrbitRank (B := B) U Y ≤ 1) :
    V.residualDrops hb Y = ∅ :=
  subset_empty_iff.mp ((h.residual_subset_relativeSupport hb hu Y).trans (h.relativeSupport_empty hb hr).subset)

end LocalHodgeRepresentation
end
end ZilberPink.Coordinates.Variation
