import ZilberPink.EllipticPowerTest

/-!
# Testing decompositions only on a closed input

Smooth pieces of subvarieties inside the input are enough.
The Hodge projections can be chosen independently at each point.
-/

namespace ZilberPink

open Set TopologicalSpace
noncomputable section

variable {X : Type} [TopologicalSpace X] [NoetherianSpace X] {e : Subvariety X → ℤ} {A : Set X}

theorem finite_optima_of_local_drops (hA : IsClosed A)
    (h : ∀ Y ∈ inside A, ∃ D : Set X, IsClosed D ∧ D ⊂ (Y : Set X) ∧
      ∀ Z ≤ Y, e Z < e Y → (Z : Set X) ⊆ D) : (optima e (inside A)).Finite := by
  classical
  let d := fun Z => if Z ∈ inside A then e Z else 0
  have he (Z) (hZ : Z ∈ inside A) : d Z = e Z := if_pos hZ
  have hd : NonDenseDrops d := by
    intro Y
    by_cases hy : Y ∈ inside A
    · obtain ⟨D,hD,hd,hf⟩ := h Y hy
      refine ⟨D,hD,hd,fun Z hz ht => ?_⟩
      rw [he Z (fun _ hx => hy (hz hx)),he Y hy] at ht
      exact hf Z hz ht
    have hh : A ∩ (Y : Set X) ⊂ (Y : Set X) :=
      lt_of_le_of_ne inter_subset_right fun h' => hy (h'.ge.trans inter_subset_left)
    refine ⟨A ∩ (Y : Set X),hA.inter Y.isClosed,hh,fun Z hz ht => ?_⟩
    have hZ : Z ∈ inside A := by
      by_contra hn
      simp only [d,if_neg hn,if_neg hy,lt_self_iff_false] at ht
    exact fun _ hx => ⟨hZ hx,hz hx⟩
  refine (hd.finite_optima A hA).subset fun Z hZ => ⟨hZ.1,fun Y hY hlt => ?_⟩
  rw [he Z hZ.1,he Y hY]
  exact hZ.2 Y hY hlt

namespace Legendre.Factors

open Coordinates

variable {S : ModelObj} {V : WeightedVariation S.M 1}

theorem finite_optima_of_point_decompositions {A : Set S.X} (hA : IsClosed A)
    (hp : ∀ x ∈ A, ∃ (d : ℕ) (s : Fin d → ℂ), Nonempty (Decomposition V.V.label (V.V.H x x) s))
    (ha : ∀ x ∈ A, V.V.pointOrbitRank x ≤ 2) : (optima V.V.data.e (inside A)).Finite := by
  letI := S.M.noetherian
  apply finite_optima_of_local_drops hA
  intro Y hY
  obtain ⟨P⟩ := S.exists_smoothPiece Y
  have hi (x : P.B.X) : P.val x ∈ A := hY (P.range_val.subset ⟨x,rfl⟩).2
  let W := WeightedVariation.pullback P.regular V
  have hh : PointDecomposable W := fun x => hp (P.val x) (hi x)
  have hw : W.V.data.a (whole P.B.X) ≤ 2 := by
    obtain ⟨x,_,he⟩ := (W.V.domain_isGreatest (whole P.B.X)).1
    rw [← he]
    exact ha (P.val x) (hi x)
  exact P.source_drops_of_nondense V.V (W.V.numerical_nondense_of_finiteOptima (hh.finiteOptima_of_domain_le_two hw))

end Legendre.Factors

end
end ZilberPink
