import ZilberPink.SlopeMonodromyOne
import ZilberPink.ComparisonMovingRank
import ZilberPink.EllipticModularRanks

/-!
# A positive period rank forces a nonconstant modular invariant

Pointwise identifications with elliptic blocks suffice.
No choice of compatible local bases is needed.
-/

namespace ZilberPink.Coordinates.EllipticField

open Set Legendre Factors IsogenyHeight JointGrowth HodgeSum
noncomputable section
variable {B : ModelObj} {I : Type} [Finite I] (W : WeightedVariation B.M 1)
    {Q : Matrix (Fin W.r) (Fin W.r) ℚ} (U : I → UpperCharts B.M)
    (hU : ∀ x, MarkedBlocks W.V Q x (fun i => (U i).value x x))

include hU in
theorem gain_of_eq {x y : B.X} (he : ∀ i, (U i).jValue x = (U i).jValue y) :
    gain W [x] y = 0 := by
  let K := adjoin W [x]
  let u := fun t i => (U i).value t t
  let v (t : B.X) := Sum.elim (Sum.elim (Fin.elim0 : Fin 0 → ℂ) (u x)) (u t)
  let R : Matrix (Fin K.r) (Fin K.r) ℚ := block (block (0 : Matrix (Fin 0) (Fin 0) ℚ) Q) Q
  have hm (t : B.X) : MarkedBlocks K.V R t (v t) := by
    let F := WeightedVariation.empty B.M 1
    have hf : MarkedBlocks F.V 0 t (Fin.elim0 : Fin 0 → ℂ) := marked_empty F.weight _
    have hx : MarkedBlocks (W.freeze x).V Q t (u x) := hU x
    exact (hf.directSum hx (F.weight.trans (W.freeze x).weight.symm)).directSum (hU t)
      ((F.plus (W.freeze x)).weight.trans W.weight.symm)
  have hp (t : B.X) (i : (Fin 0 ⊕ I) ⊕ I) : 0 < (v t i).im := by
    rcases i with ((i | i) | i)
    · exact i.elim0
    · exact (U i).pos x x ((U i).covers x)
    exact (U i).pos t t ((U i).covers t)
  have hj (i : (Fin 0 ⊕ I) ⊕ I) : Delta.J (v x i) = Delta.J (v y i) := by
    rcases i with (i | i)
    · rfl
    exact add_right_cancel (he i)
  have hr : K.V.pointOrbitRank x = K.V.pointOrbitRank y := by
    rw [(hm x).rank K.weight,(hm y).rank K.weight,classes_eq_of_J_eq (hp x) (hp y) hj]
  rw [← gain_zero_of_mem W (show x ∈ [x] from List.mem_cons_self),gain_eq,gain_eq]
  exact congrArg (fun t => t - size W [x]) hr.symm

include hU in
theorem period_zero (Y : Subvariety B.X)
    (he : ∀ x ∈ (Y : Set B.X), ∀ y ∈ (Y : Set B.X), ∀ i, (U i).jValue x = (U i).jValue y) : W.V.data.p Y = 0 := by
  obtain ⟨x,hx⟩ := Y.isIrreducible.1
  obtain ⟨y,hy,hg⟩ := width_attained W Y Y.isIrreducible.1 [x]
  rw [gain_of_eq W U hU (he x hx y hy),width_one W Y hx] at hg
  exact le_antisymm ((period_le_slope W Y).trans_eq hg.symm) (Int.natCast_nonneg _)

theorem nonconstant (T : UpperCharts B.M) (hT : ∀ x, MarkedBlocks W.V Q x (fun _ : Unit => T.value x x))
    (hp : 0 < W.V.data.p (whole B.X)) : ¬ ∃ c, ∀ x, T.jValue x = c := by
  rintro ⟨c,hc⟩
  apply hp.ne'
  exact period_zero W (fun _ : Unit => T) hT _ fun x _ y _ _ => (hc x).trans (hc y).symm

end
end ZilberPink.Coordinates.EllipticField
