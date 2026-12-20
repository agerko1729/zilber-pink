import ZilberPink.RationalSweepWhole
import ZilberPink.PointUnfreeze

/-!
# Excess relative to an irreducible input

The switch `arith` restricts the points to algebraic numbers.
Without the switch the points are arbitrary complex points.
-/

namespace ZilberPink.Coordinates.PointExcess

open Set
noncomputable section
variable {A : ModelObj} {r s : ℕ}

def drops (arith : Prop) (V : Variation A.M r) (Y : Subvariety A.X) (k : ℤ) : Set A.X :=
  {x ∈ (Y : Set A.X) | (arith → Chow.DefinedOverAlgebraics A.M.chow {x}) ∧ k ≤ V.data.e Y - V.pointOrbitRank x}

def Dense (arith : Prop) (V : Variation A.M r) (Y : Subvariety A.X) (k : ℤ) : Prop :=
  (Y : Set A.X) ⊆ closure (drops arith V Y k)

variable {arith : Prop} {V : Variation A.M r} {W : Variation A.M s} {Y : Subvariety A.X} {i j : ℤ}

theorem Dense.mono (h : Dense arith V Y i) (hk : j ≤ i) : Dense arith V Y j :=
  h.trans (closure_mono fun _ hx => ⟨hx.1,hx.2.1,hk.trans hx.2.2⟩)

theorem Dense.nonempty (h : Dense arith V Y i) : (drops arith V Y i).Nonempty := by
  obtain ⟨x,hx⟩ := Y.isIrreducible.1
  obtain ⟨z,_,hz⟩ := mem_closure_iff.mp (h hx) univ isOpen_univ (mem_univ x)
  exact ⟨z,hz⟩

theorem Dense.representation (h : Dense arith V Y i) (he : W.LocalHodgeRepresentation V) : Dense arith W Y i := by
  refine h.trans (closure_mono fun x hx => ⟨hx.1,hx.2.1,?_⟩)
  have hm := he.increment A.smooth (show point x ≤ Y from singleton_subset_iff.mpr hx.1)
  rw [V.domain_point,W.domain_point] at hm
  have hi := hx.2.2
  rw [Variation.source_defect_sdim] at hi ⊢
  omega

theorem Dense.orbit (h : Dense arith V Y i) (he : ∀ Z, W.data.a Z = V.data.a Z) : Dense arith W Y i := by
  refine h.trans (closure_mono fun x hx => ⟨hx.1,hx.2.1,?_⟩)
  rw [Variation.source_defect_sdim,he,← W.domain_point,he,V.domain_point]
  exact hx.2.2

theorem not_dense_iff : ¬ Dense True V Y 1 ↔ V.BoundsArithmeticPoints Y := by
  refine ⟨fun h => ⟨_,isClosed_closure,h,fun x hx ha ht => subset_closure ⟨hx,fun _ => ha,by omega⟩⟩,?_⟩
  rintro ⟨D,hD,hn,he⟩ h
  refine hn (h.trans (closure_minimal ?_ hD))
  rintro x ⟨hx,ha,ht⟩
  exact he x hx (ha trivial) (by omega)

theorem not_dense_of_finite (h : V.FiniteOptima) : ¬ Dense arith V Y 1 := by
  obtain ⟨D,hD,hn,he⟩ := Variation.boundsDrops_of_finite (h _ Y.isClosed)
  intro hh
  refine hn.not_ge (hh.trans (closure_minimal ?_ hD))
  rintro x ⟨hx,_,ht⟩
  exact he (point x) (singleton_subset_iff.mpr hx) (by rw [V.source_defect_point];omega) rfl

theorem finite_of_not_dense (h : ∀ Y, V.data.p Y = sdim Y → ¬ Dense False V Y 1) : V.FiniteOptima := by
  apply V.finiteOptima_iff_relativePoints.mpr
  intro Y hy he
  refine h Y hy (he.trans (closure_mono ?_))
  intro x hx
  have ht := hx.2.1
  rw [V.source_defect_point] at ht
  exact ⟨hx.1,False.elim,by omega⟩

end
end ZilberPink.Coordinates.PointExcess
