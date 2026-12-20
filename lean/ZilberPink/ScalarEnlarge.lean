import ZilberPink.ScalarProjections
import ZilberPink.ScalarPullback
import ZilberPink.NeatMarkerLevel

/-!
# Embedding the enlarged variation without losing the connected level
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ScalarChart

open MvPolynomial
variable {A : ModelObj} (F : ScalarChart A)

open Legendre.NeatMarker
variable (v : Index A → ℂ) [IrreducibleSpace (F.source v)]

variable (W : WeightedVariation A.M 1)

def family : List (WeightedVariation (F.base v).M 1) :=
  (Finset.univ.toList.map fun i : Index A => (F.parameter v i).weighted) ++
    [WeightedVariation.pullback (F.regular v) W]

theorem mem_family : WeightedVariation.pullback (F.regular v) W ∈ F.family v W :=
  List.mem_append_right _ (List.mem_singleton.mpr rfl)

theorem marker_mem (i : Index A) : (F.parameter v i).weighted ∈ F.family v W :=
  List.mem_append_left _ (List.mem_map.mpr ⟨i,by simp,rfl⟩)

theorem embedded (hv : Injective v) (z : (F.base v).X)
    (ha : Good (Finset.univ.toList.map (F.shift v z.val)) (seed W z.val))
    (hx : W.V.dimPointLie z.val = W.V.data.g (whole A.X))
    (hm : W.V.monodromyGroup z.val ≤ W.V.connectedPrincipalGroup A.smooth z.val 4) :
    let V := (WeightedVariation.sum (F.family v W)).V
    ∃ (hg : V.monodromyGroup z ≤ V.connectedPrincipalGroup (F.base v).smooth z 4)
      (H : V.AlgebraicPeriodFactor (F.base v).smooth hg (F.base v).M), H.f = id := by
  let U := WeightedVariation.pullback (F.regular v) W
  have hg := monodromy_le U (F.parameter v) (F.g v) z (F.continuous_g v) (fun _ _ => rfl) ha
    (F.maximal v W.V z hx) (F.mono v W.V z hm)
  refine ⟨hg,F.exists_identity_factor v _ z hv ?_ hg⟩
  exact fun i => WeightedVariation.MarkedProjection.of_mem _ (F.marker_mem v W i)

end ScalarChart
end
end ZilberPink.Coordinates
