import ZilberPink.QuadraticSliceMonodromy
import ZilberPink.ComparisonInverseTests

/-!
# Preservation of the moving tests and intrinsic height at a point
-/

namespace ZilberPink.Coordinates.Variation

open Function Set
noncomputable section
variable {A B : ModelObj} {r : ℕ} (V : Variation B.M r)
    {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)

theorem intrinsicHeight_pullback_point (x : A.X) :
    (V.pullback hf).intrinsicHeight (A.M.pointsOf (fun _ => x) 0) = V.intrinsicHeight (B.M.pointsOf (fun _ => f x) 0) := by
  let U := V.pullback hf
  let Y := A.M.pointsOf (fun _ => x) 0
  let Z := B.M.pointsOf (fun _ => f x) 0
  have h (k : ℕ) : U.IntrinsicBound Y k ↔ V.IntrinsicBound Z k := by
    rw [U.intrinsicBound_iff A.smooth (Z := Y) (mem_singleton _) (Legendre.CM.maximal_at_singleton _ x),
      V.intrinsicBound_iff B.smooth (Z := Z) (mem_singleton _) (Legendre.CM.maximal_at_singleton _ (f x))]
    rfl
  exact le_antisymm (U.intrinsicHeight_le Y ((h _).mpr (V.intrinsicHeight_spec Z)))
    (V.intrinsicHeight_le Z ((h _).mp (U.intrinsicHeight_spec Y)))

theorem movingTests_pullback_of_loops (hl : ∀ x : A.X, Surjective (FundamentalGroup.map hf.onPoints (A.M.point x)))
    (hV : V ∈ B.movingTests r) : V.pullback hf ∈ A.movingTests r := by
  obtain ⟨hw,hr,ha,_,hd,z,hg,hn⟩ := hV
  let x := Classical.arbitrary A.X
  have he : (V.pullback hf).NoMonodromyInvariants x := by
    rw [NoMonodromyInvariants,V.monodromy_lie_pullback_of_loops hf hl x]
    exact hn.at_point (f x)
  refine ⟨hw,hr,ha.trans_eq (hg.domain_of_loops hf hl).symm,he.period_pos A.smooth (by omega),
    fun y => ?_,x,hg.pullback_of_loops hf hl x,he⟩
  rw [monodromyDimension,V.monodromy_lie_pullback_of_loops hf hl y]
  exact hd (f y)

end
end ZilberPink.Coordinates.Variation
