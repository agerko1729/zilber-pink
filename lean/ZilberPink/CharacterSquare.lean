import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import ZilberPink.AABSquare

/-!
# The conjugation identity from the four edges of the transport square
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open unitInterval Path.Homotopic.Quotient
variable {X : Type*} [TopologicalSpace X] {x : X}

theorem commute_square (F : C(I × I,X)) {α β δ : Path x x}
    (ha : ∀ t, F (0,t) = α t) (hb : ∀ t, F (1,t) = β t)
    (h₀ : ∀ t, F (t,0) = δ t) (h₁ : ∀ t, F (t,1) = δ t) :
    FundamentalGroup.fromPath (mk δ) * FundamentalGroup.fromPath (mk α) =
      FundamentalGroup.fromPath (mk β) * FundamentalGroup.fromPath (mk δ) := by
  let h := fun (s : I) => (⟨⟨fun t => (s,t),continuous_const.prodMk continuous_id⟩,rfl,rfl⟩ : Path (s,(0:I)) (s,1))
  let v := fun (s : I) => (⟨⟨fun t => (t,s),continuous_id.prodMk continuous_const⟩,rfl,rfl⟩ : Path ((0:I),s) (1,s))
  have w := ((ha 0).trans α.source).symm
  have y := ((ha 1).trans α.target).symm
  have u := ((hb 0).trans β.source).symm
  have z := ((hb 1).trans β.target).symm
  have ea : ((h 0).map F.continuous).cast w y = α := by ext t; exact ha t
  have eb : ((h 1).map F.continuous).cast u z = β := by ext t; exact hb t
  have ec : ((v 0).map F.continuous).cast w u = δ := by ext t; exact h₀ t
  have ed : ((v 1).map F.continuous).cast y z = δ := by ext t; exact h₁ t
  have : ContractibleSpace I := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by simp⟩
  have he := ((SimplyConnectedSpace.paths_homotopic ((h 0).trans (v 1)) ((v 0).trans (h 1))).map F).pathCast w z
  rw [Path.map_trans,Path.map_trans,Path.cast_trans _ _ _ y _,Path.cast_trans _ _ _ u _,ea,ed,ec,eb] at he
  exact Path.Homotopic.Quotient.eq.mpr he

end
end ZilberPink.Energy.Characters
