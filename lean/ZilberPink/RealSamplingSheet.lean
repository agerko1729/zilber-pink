import ZilberPink.FinePrime

/-!
# Real parameters in a local sheet of a low locus through a real tuple
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Filter Coordinates MvPolynomial PrimeChart Separation
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x : ℕ → Vec n} (N : MaximalSystem L u x)

theorem exists_local_sheet (a : ℕ) (hz : ∀ i ∈ N.s, eval (x a) (N.p a i) = 0) :
    ∃ (j : Fin (dimension N.s) ↪ Fin n) (R : ℝ), Nonempty (N.FineSheet a j R) := by
  let d := (1:ℝ) + dimension N.s
  have hd : 0 < d := by unfold d; positivity
  let A := ContinuousLinearMap.id ℂ (Vec n)
  have he : fderiv ℂ (N.delta a) (x a) = A := by
    unfold delta
    rw [fderiv_sub_const,fderiv_normalized,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (N.det a))]
    exact ContinuousLinearMap.ext Matrix.one_mulVec
  have hc : ContinuousAt (fun w => d * ‖fderiv ℂ (N.delta a) w - A‖) (x a) :=
    continuousAt_const.mul ((N.delta_analytic _ _).fderiv.continuousAt.sub continuousAt_const).norm
  have hb : ∀ᶠ w in 𝓝 (x a), d * ‖fderiv ℂ (N.delta a) w - A‖ ≤ 1/2 :=
    hc.eventually (eventually_le_nhds (by dsimp only; rw [he,sub_self,norm_zero,mul_zero]; norm_num))
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hb
  obtain ⟨j,⟨T⟩⟩ := N.exists_tangentLift a
  refine ⟨j,r/(32*d),T.exists_fineSheet (by positivity) hz ?_⟩
  rw [← mul_assoc,show 32*d*(r/(32*d)) = r from mul_div_cancel₀ _ (by positivity)]
  exact hb

theorem low_conj {q : ℕ → JetRing n} (hq : LowHeight L u q) :
    LowHeight L u (fun a => (q a).map (starRingEnd ℂ)) := by
  obtain ⟨b,hb,he⟩ := hq.exists_budget
  refine ⟨b,b,b,hb,hb,hb,?_⟩
  filter_upwards [he] with a h
  obtain ⟨K,hK,hF,σ,p,hd,ht,hh,he⟩ := h
  letI := hK
  letI := hF
  exact ⟨K,hK,hF,(starRingEnd ℂ).comp σ,p,hd,ht,hh,by rw [he,MvPolynomial.map_map]⟩

theorem eval_conj (w : Vec n) (p : JetRing n) :
    eval (star w) (p.map (starRingEnd ℂ)) = star (eval w p) := by
  change eval ((starRingEnd ℂ) ∘ w) _ = _
  rw [eval_map,← eval₂_comp]
  rfl

theorem conjugate_rows (hu : Tendsto u (L : Filter ℕ) atTop) (hx : ∀ᶠ a in (L : Filter ℕ), star (x a) = x a) :
    ∀ᶠ a in (L : Filter ℕ), ∀ w ∈ PrimeChart.locus (N.prime a), ∀ i ∈ N.s, eval (star w) (N.p a i) = 0 := by
  have hi (i) (hi : i ∈ N.s) := (N.low_iff hu (low_conj (N.system.low i))).mpr (show
      ∀ᶠ a in (L : Filter ℕ), eval (x a) ((N.p a i).map (starRingEnd ℂ)) = 0 by
    filter_upwards [hx,N.system.zero] with a hx he
    rw [← hx,eval_conj,he i hi,star_zero])
  filter_upwards [(eventually_all_finset _).mpr hi] with a h w hw i hi
  have hh := eval_conj (star w) (N.p a i)
  rw [star_star,hw _ (h i hi)] at hh
  exact star_eq_zero.mp hh.symm

variable {N} {a : ℕ} {j : Fin (dimension N.s) ↪ Fin n} {R : ℝ}

theorem FineSheet.real_lift (F : N.FineSheet a j R) (hx : star (x a) = x a)
    (h : ∀ w ∈ PrimeChart.locus (N.prime a), ∀ i ∈ N.s, eval (star w) (N.p a i) = 0)
    {t} (ht : t ∈ Metric.ball (x a ∘ j) R) (he : star t = t) : star (F.lift t) = F.lift t := by
  have hm : star (F.lift t) ∈ Metric.ball (x a) (32*((1+dimension N.s)*R)) := by
    rw [Metric.mem_ball,← hx,dist_eq_norm,← star_sub,norm_star,← dist_eq_norm]
    exact F.lift_mem ht
  have hh := F.recovers _ hm (h _ (F.mem_locus ht))
  rw [show star (F.lift t) ∘ j = star (F.lift t ∘ j) from rfl,F.projects _ ht,he] at hh
  exact hh.symm

end
end ZilberPink.Precision.Locus.MaximalSystem
