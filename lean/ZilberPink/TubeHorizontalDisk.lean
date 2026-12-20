import ZilberPink.TubeHorizontalReturns

/-! Continuation agrees with a single branch along any additional path in a common disk. -/

namespace ZilberPink.Fuchsian.TotalFamily

open Set Filter Function Matrix Coordinates Infinitesimal PathCover AffineLine BoundaryFamily
open scoped Topology Matrix.Norms.Frobenius unitInterval
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {H : BoundaryFamily.Data E r}
  {s : E} {P : Finset ℂ} {x y : punctured P} {F : E × ℂ → Mat r}
  {V : Variation (model P) r} {Γ : Subgroup (RationalChange r)} {O : Set E} {R : Realization V (H.coeff s)}

namespace Atlas

variable (T : Atlas H F w a Q Γ O)

theorem exists_path_disk (hs : s ∈ O) (hc : Center H s F x R) (γ : Path x y) :
    ∃ U : E × ℂ → Mat r, Branch H U (s,y.val) ∧ ∃ L : ℝ, 0 < L ∧
      ∀ᶠ t in 𝓝 s, ∀ (ht : t ∈ O) (D : Finset ℂ) (hd : H.D t = punctured D)
        (ha : AnalyticOnNhd ℂ (H.coeff t) (punctured D)) (b c d : punctured D) (δ : Path b c),
        (∀ i, (δ i).val = (γ i).val) → ∀ η : Path c d, (∀ i, (η i).val ∈ closedBall y.val L) →
        (linearTable ha).transport.move (δ.trans η) (BoundaryFamily.mark (T.realize ht hd) b) = U (t,d.val) := by
  have hr := (T.fiber s hs).regular
  obtain ⟨U,hu,hh⟩ := exists_path_branch hr (T.returns_near hs) hc.domain hc.base γ
  obtain ⟨A,hA,Z,hZ,h⟩ := mem_nhds_prod_iff.mp hu.near
  obtain ⟨L,hL,hZ'⟩ := Metric.mem_nhds_iff.mp hZ
  refine ⟨U,hu,L/2,half_pos hL,?_⟩
  filter_upwards [hA,hh] with t hA hh ht D hd ha b c d δ hδ η hη
  have hb : b.val = H.x := by simpa only [δ.source,γ.source,←hc.base] using hδ 0
  have hcy : c.val = y.val := by simpa only [δ.target,γ.target] using hδ 1
  have hf := T.fiber t ht
  have hsol (z : ℂ) (hz : z ∈ ball y.val L) : LinearAt (H.coeff t) (fun w => U (t,w)) z :=
    (h (show (t,z) ∈ A ×ˢ Z from ⟨hA,hZ' hz⟩)).solves hf.regular hf.returns hd
  have he : Along (LinearAt (H.coeff t)) η (fun i => U (t,(η i).val)) := by
    intro i
    have hi := closedBall_subset_ball (half_lt_self hL) (hη i)
    exact ⟨_,(isOpen_ball.eventually_mem hi).mono hsol,.of_forall fun _ => rfl⟩
  rw [T.marking_at ht hd hb,(linearTable ha).transport.compose,Equiv.trans_apply,hh _ ha _ _ δ hδ]
  simpa only [η.source,η.target,hcy] using (linearTable ha).endpoint he

end Atlas

end
end ZilberPink.Fuchsian.TotalFamily
