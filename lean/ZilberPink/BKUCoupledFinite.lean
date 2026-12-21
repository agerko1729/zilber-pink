import ZilberPink.BKUCoupledLine
import ZilberPink.BKUTransferPolynomial

/-!
# Dominant correspondences of orbit loss at least two

The polynomial equation applies to the shared parts of the two
moving adjoints. The original variations may have fixed parts.
-/

namespace ZilberPink.Coordinates.Variation
open AffineLine PlaneVariation Fuchsian Set Filter
open scoped Topology
noncomputable section

variable {P Q : Finset ℂ} {r s : ℕ} (V : Variation (model P) r) (W : Variation (model Q) s)
    (hw : W.weight = V.weight)

theorem coupled_polynomial : ∃ q : MvPolynomial (Fin 2) ℂ, q ≠ 0 ∧
      ∀ Y : Subvariety ((model P).Product (model Q)),
      ((model P).regular_fst (model Q)).imageClosure Y = whole (Space P) →
      ((model P).regular_snd (model Q)).imageClosure Y = whole (Space Q) →
      (V.productSum W hw).data.a Y + 2 ≤ (V.productSum W hw).data.a (whole _) →
      (Y : Set ((model P).Product (model Q))) ⊆ DualLie.zeros P Q q := by
  let x := Classical.arbitrary (Space P)
  let y := Classical.arbitrary (Space Q)
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth (smooth P) x
  obtain ⟨E⟩ := W.exists_monodromySplit_smooth (smooth Q) y
  obtain ⟨B,Z,hb,_,hz⟩ := E.moving.variation.exists_regular_realization
  obtain ⟨q,hq,he⟩ := CurveMatch.exists_transfer_polynomial D.moving.variation E.moving.variation Z hb hz y E.fullLie
  refine ⟨q,hq,fun Y h₁ h₂ hr => ?_⟩
  by_contra hn
  obtain ⟨u,v,g,L,R,hne,ha,h₀,_,hi,hG,hrk,hv,hT⟩ :=
    V.coupled_line W hw D E h₁ h₂ (by omega) Z hz q (not_subset.mp hn)
  exact hne (he u v g L R ha h₀ (hT.mono fun t h => h.2.2.2) hi hG (by omega) hv)

theorem coupled_finite :
    {Y : Subvariety ((model P).Product (model Q)) |
      ((model P).regular_fst (model Q)).imageClosure Y = whole (Space P) ∧
      ((model P).regular_snd (model Q)).imageClosure Y = whole (Space Q) ∧
      (V.productSum W hw).data.a Y + 2 ≤ (V.productSum W hw).data.a (whole _)}.Finite := by
  obtain ⟨q,hq,he⟩ := V.coupled_polynomial W hw
  exact (DualLie.finite_dominating_zeros P Q hq).subset fun Y h => ⟨he Y h.1 h.2.1 h.2.2,h.1⟩

theorem coupled_finite_defect :
    {Y : Subvariety ((model P).Product (model Q)) |
      ((model P).regular_fst (model Q)).imageClosure Y = whole (Space P) ∧
      ((model P).regular_snd (model Q)).imageClosure Y = whole (Space Q) ∧
      (V.productSum W hw).data.e Y < (V.productSum W hw).data.e (whole _)}.Finite := by
  refine (V.coupled_finite W hw).subset ?_
  rintro Y ⟨h₁,h₂,hr⟩
  refine ⟨h₁,h₂,?_⟩
  have hn : Y ≠ whole ((model P).Product (model Q)) := by
    intro he
    rw [he] at hr
    exact lt_irrefl _ hr
  have hlt := sdim_strictMono ((model P).smooth_segre (model Q) (smooth P) (smooth Q)).1
    (lt_of_le_of_ne (le_whole Y) hn)
  simp only [source_defect_sdim] at hr
  omega

end
end ZilberPink.Coordinates.Variation
