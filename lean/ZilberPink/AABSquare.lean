import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The diagonal class of a square

If the horizontal edge is nullhomotopic, the diagonal
has the same class as the vertical edge.
-/

namespace ZilberPink.PathCover

open Path.Homotopic.Quotient unitInterval

variable {X : Type*} [TopologicalSpace X] {x : X}

theorem class_of_square (f : C(I × I,X)) {γ α β : Path x x}
    (hd : ∀ t, f (t,t) = γ t) (hv : ∀ t, f (0,t) = α t) (hh : ∀ t, f (t,1) = β t)
    (hb : mk β = refl x) : mk γ = mk α := by
  let d : Path ((0:I),(0:I)) (1,1) := ⟨⟨fun t => (t,t),continuous_id.prodMk continuous_id⟩,rfl,rfl⟩
  let v : Path ((0:I),(0:I)) (0,1) := ⟨⟨fun t => (0,t),continuous_const.prodMk continuous_id⟩,rfl,rfl⟩
  let h : Path ((0:I),(1:I)) (1,1) := ⟨⟨fun t => (t,1),continuous_id.prodMk continuous_const⟩,rfl,rfl⟩
  have h₀ := ((hd 0).trans γ.source).symm
  have h₁ := ((hv 1).trans α.target).symm
  have h₂ := ((hd 1).trans γ.target).symm
  have ed : (d.map f.continuous).cast h₀ h₂ = γ := by ext t; exact hd t
  have ev : (v.map f.continuous).cast h₀ h₁ = α := by ext t; exact hv t
  have eh : (h.map f.continuous).cast h₁ h₂ = β := by ext t; exact hh t
  have : ContractibleSpace I := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by simp⟩
  have he := ((SimplyConnectedSpace.paths_homotopic d (v.trans h)).map f).pathCast h₀ h₂
  rw [Path.map_trans,Path.cast_trans _ _ _ h₁ _,ed,ev,eh] at he
  have he' : mk γ = (mk α).trans (mk β) := Quotient.sound he
  rwa [hb,trans_refl] at he'

end ZilberPink.PathCover
