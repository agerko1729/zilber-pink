import ZilberPink.PointExcessRational

/-!
# Arbitrarily large orbit rank excess in a moving system test

In a counterexample, independent choices of points in an
ordinary power contribute at least one unit of excess per slot.
The common fixed summand costs at most its own orbit dimension
once. Both the base dimension and the rank of the moving
system grow linearly in the number of slots.
-/

namespace ZilberPink.Coordinates.PointExcess

open Set AffinePrincipal ModelObj
noncomputable section
variable {arith : Prop} {f : ℕ → ℕ} (h : Test arith f) (hf : SmallOnRays f)

include h hf in
theorem Test.on_principal {d r : ℕ} (p : PrimeChart.Pol d) (hp : p ≠ 0)
    (q : RationalPolynomial d) (hq : rationalMap d q = p)
    (V : Variation (obj p hp).M r) (Y : Subvariety (obj p hp).X) (hY : Input arith V Y) :
    ¬ Dense arith V Y 1 := by
  subst p
  have hn : q ≠ 0 := fun h' => hp (by rw [h',map_zero])
  let B := obj _ hp
  have hb : B.M.StableOverAlgebraics := stable _ (rationalMap_algebraic q) _
  let z := Classical.arbitrary B.X
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth B.smooth z
  let W := D.moving.weighted
  let C := D.fixed.weighted
  have hy : Input arith W.V Y :=
    ⟨(congrFun D.moving_period _).trans hY.1,(congrFun D.moving_period _).trans hY.2.1,hY.2.2⟩
  obtain ⟨n,hg⟩ := hf (d + W.r) (C.V.pointOrbitRank z).toNat
  intro hd
  have hd' : Dense arith (W.plus C).V Y 1 := hd.orbit D.orbit
  have ht := dense_power W C Y (fun _ => hb) z D.zero hd' n
  apply h.powers q hn W D.fullLie D.moving_rank_at D.noMonodromyInvariants hy n
  exact ht.mono (by omega)

include h hf in
theorem Test.embedded (E : EmbeddedSystem) (hr : E.RationalBase) (Y : Subvariety E.B.X)
    (hy : arith → Y = whole E.B.X) : ¬ Dense arith E.V Y 1 := by
  obtain ⟨q,hq⟩ := hr
  exact h.on_principal hf E.p E.hp q hq E.V Y ⟨E.period _,E.period _,hy⟩

theorem rationalPointTest_iff (hf : SmallOnRays f) : RationalPointTest ↔ Test False f := by
  constructor
  · intro h _ q hq B W _ _ _ _ _ _ _ _ Y _ hd
    apply not_dense_of_finite (Y:=Y) (arith:=False) (h.finiteOptima q hq W.V)
    exact hd.mono (by unfold threshold;omega)
  intro h E hr
  exact E.finite_optimal_of_finite (finite_of_not_dense (fun Y _ => h.embedded hf E hr Y False.elim))

theorem arithmeticTest_iff (hf : SmallOnRays f) : RationalSweep.ArithmeticTest ↔ Test True f := by
  constructor
  · intro h _ q hq B W _ _ _ _ _ _ _ _ Y hy hd
    have he : Y = whole B.X := hy.2.2 trivial
    subst Y
    have ht := h.drops (CMSweep.stable_open q hq) W.V (whole B.X) B.M.definedOverAlgebraics_univ
    apply not_dense_iff.mpr ((RationalSweep.zero_iff _ _).mp ((RationalSweep.bound_iff _ _).mpr ht 0))
    exact hd.mono (by unfold threshold;omega)
  intro h E hr
  exact not_dense_iff.mp (h.embedded hf E hr _ (fun _ => rfl))

end
end ZilberPink.Coordinates.PointExcess
