import ZilberPink.JointGrowthAffine

/-!
# The growth rate on the whole base with full monodromy
-/

namespace ZilberPink.Coordinates.JointGrowth

open Set WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w)

theorem samples_transport (L : List B.X) (x : B.X) (γ : Path (B.M.point x) (B.M.point x)) :
    ((samples W L).V.transportChange γ).l = 1 := by
  induction L with
  | nil => exact Subsingleton.elim (α:=Mat 0) _ _
  | cons y L ih =>
    let U := samples W L
    let V := W.freeze y
    have hv : (V.V.transportChange γ).l = 1 := W.V.freeze_transport y x γ
    have hu : (U.V.transportChange γ).l = 1 := ih
    change ((U.V.directSum V.V (U.weight.trans V.weight.symm)).transportChange γ).l = 1
    rw [Variation.directSum_transport,hu,hv,HodgeSum.block_one]

theorem samples_domain (L : List B.X) (Y : Subvariety B.X) : (samples W L).V.data.a Y = size W L := by
  obtain ⟨y,_,hy⟩ := ((samples W L).V.domain_isGreatest Y).1
  exact hy.symm.trans (size_eq W L y).symm

theorem width_domain (L : List B.X) (Y : Subvariety B.X) :
    width W Y L = (adjoin W L).V.data.a Y - size W L := by
  let U := (adjoin W L).V
  have he := U.domain_isGreatest Y
  obtain ⟨x,hx,hg⟩ := width_attained W Y Y.isIrreducible.1 L
  obtain ⟨y,hy,hm⟩ := he.1
  have h₁ := he.2 ⟨x,hx,rfl⟩
  have h₂ := gain_le_width W Y L hy
  rw [gain_eq] at hg h₂
  dsimp only [U] at h₁ hm
  omega

theorem width_eq_of_full {z : B.X} (h : W.V.FullMonodromyLie B.smooth z) (L : List B.X) :
    width W univ L = W.V.data.a (whole B.X) := by
  change width W (whole B.X) L = _
  rw [width_domain]
  have he : (adjoin W L).V.data.a (whole B.X) = (samples W L).V.data.a (whole B.X) + W.V.data.a (whole B.X) :=
    Variation.directSum_generic_additive (samples W L).V ((samples W L).weight.trans W.weight.symm) h (samples_transport W L)
  rw [he,samples_domain,add_sub_cancel_left]

theorem slope_eq_of_full {z : B.X} (h : W.V.FullMonodromyLie B.smooth z) : slope W univ = W.V.data.a (whole B.X) := by
  obtain ⟨L,hL⟩ := slope_attained W univ univ_nonempty
  exact hL.symm.trans (width_eq_of_full W h L)

theorem slope_le_domain (Y : Subvariety B.X) : slope W Y ≤ W.V.data.a Y := by
  obtain ⟨x,hx,hg⟩ := width_attained W Y Y.isIrreducible.1 []
  exact (slope_le_width W Y Y.isIrreducible.1 []).trans (hg.symm.le.trans
    ((gain_le _ _ _).trans ((W.V.domain_isGreatest _).2 ⟨x,hx,rfl⟩)))

end
end ZilberPink.Coordinates.JointGrowth
