import ZilberPink.DyadicPullInduced

/-! It suffices to test dyadic trace finiteness at one mark of the three-point line. -/

namespace ZilberPink.RiemannCover

open PathCover Set Function Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine Arithmetic Fuchsian

variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r}
  (hp : ∀ z ∈ P, IsAlgebraic ℚ z) {x : Space P} (hx : IsAlgebraic ℚ (planePoint x).val)

theorem hodgeReturns_moving_iff (D : V.MonodromySplit (smooth P) x) :
    HodgeReturns hp hx D.moving.variation ↔ HodgeReturns hp hx V :=
  (finite_traceOrbit_iff_hodgeReturns hp hx D.moving.variation).symm.trans
    ((hasAdjoint_iff hp hx D).symm.trans (hasAdjoint_iff_original_returns hp hx D))

def ThreePointReturns {y : Space Fricke.points} (hy : IsAlgebraic ℚ (planePoint y).val) : Prop :=
  ∀ W : WeightedVariation (model Fricke.points) 0, HodgeReturns algebraic_zero_one hy W.V

variable {y : Space Fricke.points} {hy : IsAlgebraic ℚ (planePoint y).val}

theorem hodgeReturns_of_belyi {Q : Finset ℂ} (hQ : P ⊆ Q) (ha : ∀ z ∈ Q, IsAlgebraic ℚ z)
    (C : PolynomialCover Q {0,1}) {n : ℕ} (R : DirectImage.Charts C.regular n)
    (h : HodgeReturns algebraic_zero_one hy (R.push (V.pullback (inclusion_regular hQ)))) :
    HodgeReturns hp hx V := by
  obtain ⟨u,hu⟩ := C.onto (AffineLine.of 2 (by norm_num))
  obtain ⟨v,hv⟩ := C.onto (AffineLine.of 3 (by norm_num))
  have hne : C.f u ≠ C.f v := by
    rw [hu,hv]
    intro e
    have := congrArg AffineLine.coord e
    norm_num at this
  obtain ⟨w,hw,hz⟩ := Specialization.algebraic_near (AffineLine.coord u)
    ((isOpen_punctured Q).mem_nhds (coord_notMem u))
  let z := AffineLine.of w hw
  have hn : AffineLine.inclusion hQ u ≠ AffineLine.inclusion hQ v := (AffineLine.inclusion_injective hQ).ne (ne_of_apply_ne C.f hne)
  apply (hodgeReturns_pullback_iff (inclusion_regular hQ) ha hp V (x:=z) hz hx ⟨u,v,hn⟩).mp
  exact hodgeReturns_of_push C.regular ha algebraic_zero_one (x:=z) hz hy ⟨u,v,hne⟩ R _ h

theorem ThreePointReturns.line (h : ThreePointReturns hy) (U : Variation (model P) r) :
    HodgeReturns hp hx U := by
  obtain ⟨D⟩ := U.exists_monodromySplit_smooth (smooth P) x
  apply (hodgeReturns_moving_iff hp hx D).mp
  obtain ⟨Q,hQ,ha,⟨C⟩⟩ := exists_belyi_cover P hp
  obtain ⟨n,⟨R⟩⟩ := C.regular.exists_directImageCharts C.cover ((model {0,1}).point y) (C.finite y)
  let W := D.moving.variation.pullback (inclusion_regular hQ)
  exact hodgeReturns_of_belyi hp hx hQ ha C R (h ⟨_,R.push W,rfl⟩)

theorem threePointReturns_iff (hy : IsAlgebraic ℚ (planePoint y).val) :
    ThreePointReturns hy ↔ ∀ (P : Finset ℂ) (hp : ∀ z ∈ P, IsAlgebraic ℚ z)
      (x : Space P) (hx : IsAlgebraic ℚ (planePoint x).val) (r : ℕ) (V : Variation (model P) r),
      HodgeReturns hp hx V :=
  ⟨fun h _ hp _ hx _ V => h.line hp hx V,fun h W => h _ algebraic_zero_one y hy W.r W.V⟩

end
end ZilberPink.RiemannCover
