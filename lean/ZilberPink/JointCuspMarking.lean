import ZilberPink.JointCuspScale

/-!
# Simultaneous monodromy logarithms in an actual variation

Parallel transport on the exponential covering is computed in the
original lattice marking at an interior point. Coordinate turns give
integral isometries. Their positive powers have commuting rational
nilpotent logarithms.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter JointCusp NormedSpace
open scoped Matrix.Norms.Elementwise Topology

noncomputable section

variable {X : Type} [TopologicalSpace X] {n r d k : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {f : Vec k × Vec d → X}

theorem cusp_marking (hf : ∀ x, x.1 ∈ PuncturedCube.region k → x.2 ∈ Metric.ball 0 1 → M.AnalyticSource f x) :
    ∃ (b : X) (H : Vec k × Vec d → Mat r) (e : Fin k → RationalChange r),
      (∀ i, (e i).integral) ∧ Pencils V.weight V.label (V.Q b) H (fun i => (e i).l) ∧
      ∀ x ∈ region k d, ∃ γ : Path (M.point (f (down x.1,x.2))) (M.point b), (V.transportedFrame γ).val = H x := by
  let p := fun x : Vec k × Vec d => (down x.1,x.2)
  let g := f ∘ p
  have hg : ∀ x ∈ region k d, M.AnalyticSource g x := by
    intro x hx
    have hp : AnalyticAt ℂ p x := ((analytic_down _).comp analyticAt_fst).prod analyticAt_snd
    intro n q hq hq₀
    exact hf (p x) (down_mem hx.1) hx.2 (p ∘ q) (hp.comp_of_eq hq hq₀) (congrArg p hq₀)
  obtain ⟨H,hH,hD⟩ := V.exists_parallel_source isOpen_region hg (base k d)
  have he (i : Fin k) (u : region k d) : g (deck i d u) = g u := by
    change f (down (u.val.1+Pi.single i 1),u.val.2) = f (down u.val.1,u.val.2)
    rw [down_shift]
  choose e hi hq hshift using fun i => hD (deck i d) (he i)
  refine ⟨g (base k d),H,e,hi,⟨fun x hx => (hH x hx).1,fun x hx i => hshift i ⟨x,hx⟩,?_,hq⟩,fun x hx => (hH x hx).2⟩
  intro i
  ext j l
  obtain ⟨q,hq⟩ := (e i).l_rat j l
  simp [← hq]

theorem cusp_pencils (hf : ∀ x, x.1 ∈ PuncturedCube.region k → x.2 ∈ Metric.ball 0 1 → M.AnalyticSource f x) :
    ∃ (b : X) (H : Vec k × Vec d → Mat r) (m : Fin k → ℕ) (N : Fin k → Mat r),
      (∀ i, 0 < m i) ∧ Logs N ∧ Pencils V.weight V.label (V.Q b) H (fun i => exp (N i)) ∧
      ∀ x ∈ region k d, ∃ γ : Path (M.point (f (power m (down x.1),x.2))) (M.point b), (V.transportedFrame γ).val = H x := by
  obtain ⟨b,H,e,hi,h,hγ⟩ := V.cusp_marking hf
  obtain ⟨m,N,hm,hn,he,_⟩ := h.exists_logs hi
  refine ⟨b,fun x => H (scale m x.1,x.2),m,N,hm,hn,h.scaled hm he,fun x hx => ?_⟩
  rw [← down_scale]
  exact hγ (scale m x.1,x.2) ⟨scale_mem hm hx.1,hx.2⟩

end
end ZilberPink.Coordinates.Variation
