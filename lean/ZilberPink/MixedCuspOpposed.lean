import ZilberPink.MovingTestStability

/-! # Complementary opposite steps on every graded piece of a limiting filtration -/

namespace ZilberPink.Coordinates.WeightEstimate.Chains

open Module Matrix SplitLimit

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {N L : Mat r} {D : Chains N}

theorem LimitFiltration.opposite_sum (h : D.LimitFiltration w a L) (j p : ℤ) :
    D.jump (stepSpace a L p) j + D.jump (stepSpace a L (w+j+1-p)) j = D.jump ⊤ j := by
  obtain ⟨Q,B,hB,hl⟩ := h.split
  rcases le_total j 0 with hj | hj
  · exact hB.negative_jump D hl h.det h.lower hj p
  have ha := hB.opposite_jump D hl h.det h.lower j p
  have hb := hB.opposite_jump D hl h.det h.lower j (w+j+1-p)
  have hc := hB.negative_jump D hl h.det h.lower (neg_nonpos.mpr hj) (p-j)
  rw [show w+1-(w+j+1-p) = p-j by omega] at hb
  rw [show w+-j+1-(p-j) = w+1-p by omega,D.jump_top_neg] at hc
  omega

theorem jump_bar (D : Chains N) (hr : N.map (starRingEnd ℂ) = N) (U : Submodule ℂ (Vec r)) (j : ℤ) :
    D.jump (bar U) j = D.jump U j := by
  have he (i : ℤ) : bar U ⊓ D.level i = bar (U ⊓ D.level i) := by
    ext v
    change (star v ∈ U ∧ v ∈ D.level i) ↔ (star v ∈ U ∧ star v ∈ D.level i)
    exact and_congr_right fun _ => ⟨level_star D hr,fun hv => by simpa only [star_star] using level_star D hr hv⟩
  unfold jump
  rw [he,he,finrank_bar,finrank_bar]

theorem LimitFiltration.opposed_level (h : D.LimitFiltration w a L) (j p : ℤ) :
    D.level j ⊓ stepSpace a L p ⊓ (D.level j ⊓ bar (stepSpace a L (w+j+1-p)) ⊔ D.level (j-1)) ≤ D.level (j-1) := by
  obtain ⟨Q,B,hB,hl⟩ := h.split
  rintro v ⟨⟨hv,hf⟩,hg⟩
  refine hB.prev D hl hv (Submodule.mem_sup_left hf) (q := w+j+1-p) ?_ (by omega)
  obtain ⟨s,hs,t,ht,rfl⟩ := Submodule.mem_sup.mp hg
  exact Submodule.mem_sup.mpr ⟨star s,hs.2,star t,level_star D hB.n.1 ht,(star_add ..).symm⟩

theorem LimitFiltration.covers_level (h : D.LimitFiltration w a L) (j p : ℤ) :
    D.level j ≤ D.level j ⊓ stepSpace a L p ⊔ D.level j ⊓ bar (stepSpace a L (w+j+1-p)) ⊔ D.level (j-1) := by
  let F := stepSpace a L p
  let G := bar (stepSpace a L (w+j+1-p))
  let U := D.level j ⊓ F
  let V := D.level j ⊓ G
  let W := D.level (j-1)
  have hw : W ≤ D.level j := D.level_mono (by omega)
  have hf : U ⊓ (V ⊔ W) = F ⊓ W :=
    le_antisymm (le_inf (inf_le_left.trans inf_le_right) (h.opposed_level j p))
      (le_inf (le_inf (inf_le_right.trans hw) inf_le_left) (inf_le_right.trans le_sup_right))
  have hg : V ⊓ W = G ⊓ W :=
    le_antisymm (inf_le_inf_right _ inf_le_right) (le_inf (le_inf (inf_le_right.trans hw) inf_le_left) inf_le_right)
  have ha := Submodule.finrank_sup_add_finrank_inf_eq U (V ⊔ W)
  have hb := Submodule.finrank_sup_add_finrank_inf_eq V W
  rw [hf] at ha
  rw [hg] at hb
  obtain ⟨Q,B,hB,_⟩ := h.split
  have hc : D.jump F j + D.jump G j = D.jump ⊤ j := by
    rw [show G = bar _ from rfl,jump_bar D hB.n.1]
    exact h.opposite_sum j p
  unfold jump at hc
  rw [top_inf_eq,top_inf_eq,inf_comm F (D.level j),inf_comm G (D.level j)] at hc
  change (finrank ℂ U : ℤ) - finrank ℂ ↥(F ⊓ W) + ((finrank ℂ V : ℤ) - finrank ℂ ↥(G ⊓ W)) =
    (finrank ℂ (D.level j) : ℤ) - finrank ℂ W at hc
  change D.level j ≤ U ⊔ V ⊔ W
  rw [sup_assoc]
  have he : U ⊔ (V ⊔ W) ≤ D.level j := sup_le inf_le_left (sup_le inf_le_left hw)
  change finrank ℂ ↥(U ⊔ (V ⊔ W)) + finrank ℂ ↥(F ⊓ W) = finrank ℂ U + finrank ℂ ↥(V ⊔ W) at ha
  change finrank ℂ ↥(V ⊔ W) + finrank ℂ ↥(G ⊓ W) = finrank ℂ V + finrank ℂ W at hb
  have ht : finrank ℂ (D.level j) ≤ finrank ℂ ↥(U ⊔ (V ⊔ W)) := by omega
  exact (Submodule.eq_of_le_of_finrank_le he ht).ge

end ZilberPink.Coordinates.WeightEstimate.Chains
