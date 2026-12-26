import ZilberPink.Spectrum.Presentations.Comparison

/-!
# Quadratic tails from four endpoints

In a single completion, the law from the start to the true midpoint
is dominated in absolute threshold tests by the law of the segment.
Consequently bounds from a reference to the four endpoints control
all the outer tails needed in Appendix A.3 of the manuscript.
-/

namespace ZilberPink.Transport
open MeasureTheory Filter
noncomputable section

theorem exists_exhausts : ∃ M, Exhausts M := by
  classical
  have hn (n : ℕ) : ∃ M : Mesh, M.Covers n (1/((n:ℝ)+1)) := by
    have hc : IsCompact (Set.Icc (-(n:ℝ)) (n:ℝ)) := isCompact_Icc
    obtain ⟨u,_,hu,he⟩ := hc.finite_cover_balls (show 0 < 1/((n:ℝ)+1) by positivity)
    refine ⟨⟨insert 0 hu.toFinset,by simp⟩,fun x hx => ?_⟩
    obtain ⟨z,hz,hd⟩ := Set.mem_iUnion₂.mp (he (abs_le.mp hx))
    exact ⟨z,by simp [hz],(Metric.mem_ball.mp hd).le⟩
  choose M hM using hn
  refine ⟨M,fun L d hd => ?_⟩
  filter_upwards [eventually_ge_atTop L,
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hd)] with n hl hn
  intro x hx
  obtain ⟨v,hv,he⟩ := hM n x (hx.trans (Nat.cast_le.mpr hl))
  exact ⟨v,hv,he.trans hn.le⟩

theorem Law.transformed_dominated (P : Law) (f : ℝ → ℝ)
    (hf : Continuous f) (hb : ∀ x, |f x| ≤ |x|) :
    (P.transformed f hf hb).Dominated P := by
  intro s hs
  have hr : Continuous (Law.residual s) := by unfold Law.residual; fun_prop
  rw [Law.firstAbove,Law.firstAbove,← Law.residual_integral_eq _ hs,← Law.residual_integral_eq _ hs]
  change (∫ x, Law.residual s x ∂P.μ.map f) ≤ _
  rw [integral_map hf.measurable.aemeasurable hr.aestronglyMeasurable]
  have hi := P.integrable_of_bound (hr.comp hf) fun x =>
    ⟨(Law.residual_bounds hs _).1,((Law.residual_bounds hs _).2.trans (hb x))⟩
  exact integral_mono hi (P.residual_integrable hs)
    (fun x => max_le_max (sub_le_sub_right (hb x) s) le_rfl)

namespace RelativeLaws
variable {ι : Type*} {l : Filter ι} {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)]
    (P : ∀ i, RelativeLaws (X i)) {x y z : ∀ i, X i}

theorem smallTails_reverse (h : SmallTails l (fun i => (P i).law (x i) (y i))) :
    SmallTails l (fun i => (P i).law (y i) (x i)) := by
  refine Law.smallTails_of_dominated (Eventually.of_forall fun i s _ => ?_) h
  rw [Law.firstAbove,Law.firstAbove,(P i).reverse,(P i).reverse,add_comm]

theorem smallTails_triangle (hx : SmallTails l (fun i => (P i).law (x i) (y i)))
    (hy : SmallTails l (fun i => (P i).law (y i) (z i))) :
    SmallTails l (fun i => (P i).law (x i) (z i)) :=
  Law.smallTails_of_split (Eventually.of_forall fun i => (P i).split _ _ _) hx hy

end RelativeLaws
end
end ZilberPink.Transport

namespace ZilberPink.Spectrum.Presentation
open Transport Filter
noncomputable section
variable {α : Type*} {L : Ultrafilter α}

namespace Shifted.Ends
variable {X : Type*} [Lattice X] {T : Shifted L X} {O : X} (A : T.Ends O)

theorem center_dominated : ((T.laws O).law A.left.point A.center).Dominated A.law := by
  intro s hs
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨M,hM⟩ := exists_exhausts
  obtain ⟨m,hm⟩ := ((A.law.smallTails_const (l:=pure ())).mesh hM he).exists
  change (M m).error A.law < ε at hm
  let b := A.approx (M m)
  let P := T.laws O
  have hh := P.split A.left.point b A.center s 0 hs le_rfl
  rw [add_zero,show P.law A.left.point b = (M m).firstLaw A.law from first_law _ _ _] at hh
  have hd := (P.law b A.center).first_moment_le_norm
  rw [P.second,Real.sqrt_sq dist_nonneg,dist_comm] at hd
  exact hh.trans (add_le_add (A.law.transformed_dominated _ _ _ s hs)
    (hd.trans ((A.bound (M m)).trans hm.le)))

end Shifted.Ends

variable {γ : Type} [Fintype γ] {ι : Type*} {l : Filter ι} {E : Pair γ} {P : ι → Panel L γ}
    (Y : ∀ i, Endpoints E (P i)) (r : ∀ i, (P i).lattice.Complete (Y i).O)

/-- The reference can move with the outer index and need not be
the base point of the completion. -/
theorem tight_of_reference
    (hx : ∀ b, SmallTails l (fun i => ((P i).lattice.laws (Y i).O).law (r i) ((Y i).left b).point))
    (hy : ∀ b, SmallTails l (fun i => ((P i).lattice.laws (Y i).O).law (r i) ((Y i).right b).point)) :
    Tight l Y := by
  let V i := (P i).lattice.laws (Y i).O
  have hs (b) : SmallTails l (fun i => ((Y i).segment b).law) :=
    RelativeLaws.smallTails_triangle V (RelativeLaws.smallTails_reverse V (hx b)) (hy b)
  have hm (b) : SmallTails l (fun i => (V i).law (r i) ((Y i).segment b).center) :=
    RelativeLaws.smallTails_triangle V (hx b)
      (Law.smallTails_of_dominated (Eventually.of_forall fun i => ((Y i).segment b).center_dominated) (hs b))
  exact ⟨fun b => by cases b <;> apply hs,
    RelativeLaws.smallTails_triangle V (RelativeLaws.smallTails_reverse V (hm false)) (hm true)⟩

end
end ZilberPink.Spectrum.Presentation
