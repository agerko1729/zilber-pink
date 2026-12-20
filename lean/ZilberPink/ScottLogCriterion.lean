import ZilberPink.ScottLogFlat
import ZilberPink.ScottLogTrace
import ZilberPink.ScottMotionArithmetic
import ZilberPink.AdjointMeridianLie

/-! Lie centralizer ranks of the original variation suffice for arithmetic motion of its ordinary returns. -/

namespace ZilberPink.ScottLog

open Set Filter Function Matrix Coordinates Fuchsian
open PlaneVariation PlaneFlag Infinitesimal AffineLine PathCover
open RiemannCover.Inertia Physical ConjugateReturn LogDegree MeridianLimit
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {A : ℂ → Mat r} {d : Fin r → ℤ} {N : PolMat r}

open ScottMotion GroupRigidity

variable {V : Variation (model P) r} {x : punctured P} {n : ℕ}
    (C : Realization V A) (h : NormalSplit P A d) (b : MeridianCircuit x n)

theorem criterion_of_split (D : V.MonodromySplit (smooth P) (of x.val x.property))
    (hr : ∑ i, (D.moving.variation.loopMatrices (classicalLine P) x (b.loop i) - 1).rank ≤ 2 * D.s) :
    AlgebraicMotion C h x := by
  obtain ⟨S⟩ := (D.moving.variation.planeAtlas (line_curve P)).exists_splitting
  let R := Global.realization S.frame
  have hn := normalSplit_of_splitting S
  intro σ y e hy he hm g
  let ρ := moved R hn σ e
  let τ := D.moving.variation.loopMatrices (classicalLine P) x
  have hρ (g) : ρ g ∈ D.E.bracketGroup := monodromy_preserves_bracket D _ (moved_mem R hn σ e hy g)
  have hk (v : Vec D.s) (h : ∀ g, (ρ g).mulVec v = v) : v = 0 := by
    have hh := fixed_zero D _ _ (moved_fixed R hn σ e hy v h)
    exact funext fun i => (map_eq_zero σ.symm).mp (congrFun hh i)
  have hl (i) : Similar (ρ (b.loop i)) (τ (b.loop i)) := paired R hn σ b e he hm i
  apply ScottLog.algebraic_trace D b.circuit ρ hρ (moved C h σ e) (moved_mem C h σ e hy)
    (moved_acts x C σ hy h D R hn e) hk ?_ ?_ g
  · exact (Finset.sum_le_sum fun i _ => rank_le (hl i)).trans hr
  intro i
  refine ⟨τ (b.loop i),det_ne_zero_of_right_inverse (B:=τ (b.loop i)⁻¹) (by rw [←map_mul,mul_inv_cancel,map_one]),
    ?_,hl i⟩
  obtain ⟨T,hT⟩ := D.moving.variation.loopMatrices_integral (classicalLine P) x (b.loop i)
  intro j k
  change IsAlgebraic ℚ (D.moving.variation.loopMatrices (classicalLine P) x (b.loop i) j k)
  rw [←hT]
  change IsAlgebraic ℚ (T j k : ℂ)
  simpa using isAlgebraic_algebraMap (A:=ℂ) (T j k : ℚ)

theorem criterion (hr : ∑ i, lieCodim V (of x.val x.property) (V.loopMatrices (classicalLine P) x (b.loop i)) ≤
      2 * V.monodromyDimension (of x.val x.property)) :
    AlgebraicMotion C h x := by
  let z := of x.val x.property
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth (smooth P) z
  apply criterion_of_split C h b D
  have hh (i) : lieCodim V z (V.loopMatrices (classicalLine P) x (b.loop i)) =
      (D.moving.variation.loopMatrices (classicalLine P) x (b.loop i) - 1).rank := by
    obtain ⟨u,hu⟩ := (planeLoops_bijective z).2 (b.loop i)
    change lieCodim V z (V.loopMatrices (classicalLine P) (planePoint z) (b.loop i)) =
      (D.moving.variation.loopMatrices (classicalLine P) (planePoint z) (b.loop i)-1).rank
    rw [←hu,planeLoops_matrix,planeLoops_matrix,lieCodim_piMatrices]
  simpa only [←hh,D.rank_eq] using hr

end
end ZilberPink.ScottLog
