import ZilberPink.MotionRealizationBounded
import ZilberPink.PeriodMovingCover

/-!
# The ordinary character of the moving system is independent of its splitting
-/

namespace ZilberPink.Coordinates.Variation

variable {A : ModelObj} {r s : ℕ} {V : Variation A.M r} {W : Variation A.M s} {z w : A.X}

theorem LoopInclusion.equalLoopTraces_of_rank (h : V.LoopInclusion W z) (he : r = s) :
    V.EqualLoopTraces W := by
  subst s
  intro x γ
  obtain ⟨T,hT,ht⟩ := h.change_point x
  exact Scott.trace_eq_of_similar (Matrix.mulVec_injective_iff_isUnit.mp hT)
    (ht (.fromPath (.mk γ)))

theorem MonodromySplit.equalLoopTraces_change (D : V.MonodromySplit A.smooth z) (E : V.MonodromySplit A.smooth w) :
    D.moving.variation.EqualLoopTraces E.moving.variation :=
  (E.loopInclusion_change D).equalLoopTraces_of_rank ((D.rank_at w).symm.trans E.rank_eq.symm)

end ZilberPink.Coordinates.Variation

namespace ZilberPink.ScottMotion

open Set Filter Function Matrix Coordinates Fuchsian
open PlaneVariation Infinitesimal LogDegree AffineLine PathCover Energy.Characters ConjugateReturn
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {x y z : punctured P}
    {e : Change ⟨P,x⟩ ⟨P,y⟩} {f : Change ⟨P,y⟩ ⟨P,z⟩}

open Equations.Filtered
variable {r s : ℕ} {V : Variation (model P) r} {W : Variation (model P) s}

theorem omission_of_equal_rank (he : r = s) (ht : V.EqualLoopTraces W) :
    OmitsDisks V x ↔ OmitsDisks W x := by
  subst s
  rw [omitsDisks_iff_readings,omitsDisks_iff_readings,readings_congr ht]

theorem omissions_change_split {a b : Space P} (D : V.MonodromySplit (smooth P) a)
    (E : V.MonodromySplit (smooth P) b) : OmitsDisks D.moving.variation x ↔ OmitsDisks E.moving.variation x :=
  omission_of_equal_rank ((D.rank_at (A:=ClosedFamily.plane P) b).symm.trans E.rank_eq.symm)
    (D.equalLoopTraces_change (A:=ClosedFamily.plane P) E)

end
end ZilberPink.ScottMotion
