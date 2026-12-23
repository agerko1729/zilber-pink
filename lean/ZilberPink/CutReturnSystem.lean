import ZilberPink.ReachableMotion
import ZilberPink.LevelReturnPoints
import ZilberPink.CutReturnDimension

/-!
# Cutting a positive-dimensional low locus by low equations
-/

/-!
## Varying just one free value in a regular polynomial chart
-/

namespace ZilberPink.Precision.Locus

open Set Function Filter Metric Coordinates MvPolynomial PrimeChart Separation Module RealSampling
open scoped Topology
noncomputable section

variable {n : ℕ}

variable {s : Finset (Fin n)} {p : PolyField n} {y : Vec n}

theorem exists_free_index (h : 0 < dimension s) : ∃ i, i ∉ s := by
  by_contra! hh
  have hs : free s = ⊥ := by
    apply le_bot_iff.mp
    exact fun v hv => funext fun i => hv i (hh i)
  rw [dimension,hs,finrank_bot] at h
  exact lt_irrefl _ h

theorem Chart.move_free (A : Chart s p y) {V : Set (Vec n)} (ho : IsOpen V)
    (hy : y ∈ regularRegion s p V) {i : Fin n} (hi : i ∉ s) {D : Set ℂ} (hD : Dense D) :
    ∃ w, JoinedIn (regularRegion s p V ∩ PrimeChart.locus A.prime) y w ∧
      eval w (p i) ∈ D ∧ ∀ j ≠ i, eval w (p j) = eval y (p j) := by
  have h : Pi.single i (1:ℂ) ∈ free s := by
    intro j hj
    have h : j ≠ i := fun e => hi (e ▸ hj)
    simp [h]
  obtain ⟨v,hv⟩ := (range_directions s _).mpr h
  let b := eval y (p i)
  let u := fun z : ℂ => (z-b) • v
  have hu : Tendsto u (𝓝 b) (𝓝 0) := by
    have ht : Continuous u := (continuous_id.sub continuous_const).smul continuous_const
    simpa only [u,sub_self,zero_smul] using ht.tendsto b
  have hc : Tendsto (A.c ∘ u) (𝓝 b) (𝓝 y) := by
    simpa only [A.center] using A.analytic.continuousAt.tendsto.comp hu
  have hd : ∀ᶠ t in 𝓝 y, (atPoint p t).det ≠ 0 := by
    have h : eval y (jac p).det ≠ 0 := by rw [RingHom.map_det]; exact A.det
    exact ((jac p).det.continuous_eval.continuousAt.eventually_ne h).mono fun t ht => by
      rw [RingHom.map_det] at ht
      exact ht
  have hr := hc.eventually ((ho.eventually_mem hy.1).and (hd.and (A.near_region ho hy)))
  obtain ⟨z,hz,he,ho',hd',hj⟩ := ((mem_closure_iff_frequently.mp (hD b)).and_eventually
    ((hu.eventually A.equation).and hr)).exists
  let w := A.c (u z)
  have hh (j) : eval w (p j) = eval y (p j) + (z-b) * (Pi.single i (1:ℂ) : Vec n) j := by
    change values p w = values p y + directions s ((z-b) • v) at he
    rw [map_smul,hv] at he
    exact congrFun he j
  have hv (j) (h : j ≠ i) : eval w (p j) = eval y (p j) := by simp [hh,h]
  have hw : w ∈ regularRegion s p V := ⟨ho',hd',fun j h => (hv j (fun e => hi (e ▸ h))).trans (hy.2.2 j h)⟩
  refine ⟨w,A.joined_prime ho (hj hw).1,?_,hv⟩
  have he : eval w (p i) = z := by rw [hh,Pi.single_eq_same,mul_one]; dsimp [b]; ring
  rwa [he]

end
end ZilberPink.Precision.Locus

/-! ## Dimension reduction -/

namespace ZilberPink.Precision.Locus

open Set Function Filter Metric Coordinates MvPolynomial PrimeChart Separation Module RealSampling
open scoped Topology
noncomputable section

variable {n : ℕ}

variable {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x : ℕ → Vec n} {P : ℕ → Finset (JetRing (n+n))}

namespace MaximalSystem
variable (N : MaximalSystem L u x)

theorem exists_curve_cut (hu : Tendsto u (L : Filter ℕ) atTop) (hd : 0 < dimension N.s)
    (hP : LowHeightList L u P) (hx : ∀ᶠ a in (L : Filter ℕ), x a ∈ positive (P a)) :
    ∃ (w : ℕ → Vec n) (T : MaximalSystem L u w), dimension T.s = 1 ∧
      ∀ᶠ a in (L : Filter ℕ), JoinedIn (N.region a (P a)) (x a) (w a) ∧ N.prime a ≤ T.prime a := by
  classical
  obtain ⟨i,hi⟩ := exists_free_index hd
  obtain ⟨y,hy,hh⟩ := N.exists_reachable_sample hu hP hx
  let D := ⋃ k, HeightBox.scalars k
  have ht : Dense Dᶜ := (countable_iUnion fun k => (HeightBox.scalars_finite k).countable).dense_compl ℂ
  have h (a) : ∃ w, JoinedIn (N.region a (P a)) (x a) (y a) →
      JoinedIn (N.region a (P a)) (x a) w ∧ ¬ IsAlgebraic ℚ (eval w (N.p a i)) ∧
      ∀ j ≠ i, eval w (N.p a j) = eval (y a) (N.p a j) := by
    by_cases h : JoinedIn (N.region a (P a)) (x a) (y a)
    · obtain ⟨A⟩ := exists_chart N.s h.target_mem.1.2.1
      obtain ⟨w,hw,hn,he⟩ := A.move_free (isOpen_positive _) h.target_mem.1 hi ht
      rw [(N.chart a).prime_eq_at_regular A h.source_mem.1.2.2 h.target_mem.2] at hw
      exact ⟨w,fun _ => ⟨h.trans hw,fun h => hn (mem_iUnion.mpr ((HeightBox.exists_scalars_iff _).mpr h)),he⟩⟩
    exact ⟨0,fun hz => (h hz).elim⟩
  choose w hw using h
  have hw' := hh.mono fun a ha => hw a ha
  obtain ⟨T⟩ := exists_maximalSystem hu w
  let f := fun a => values (N.p a)
  have hf : PolynomialMap L u f := fun j => ⟨_,N.system.low j,fun _ _ => rfl⟩
  have hc := hf.small hu hy
  have hn : ¬ Small L u w := by
    intro hs
    obtain ⟨_,_,hs'⟩ := hf.small hu hs
    obtain ⟨a,hw,J,hJ,_,hm,_⟩ := (hw'.and hs').exists
    letI := hJ
    exact hw.2.1 ((Algebra.IsAlgebraic.isAlgebraic (R:=ℚ) (⟨_,hm i⟩:J)).algHom J.val)
  have he : ∀ᶠ a in (L : Filter ℕ), ∀ j ≠ i, N.p a j - C (f a (y a) j) ∈ (T.prime a).asIdeal := by
    apply eventually_all.mpr
    intro j
    by_cases hj : j = i
    · exact .of_forall fun _ h => (h hj).elim
    have h' := (T.low_iff hu ((N.system.low j).sub (hc.coeff j) hu)).mpr (hw'.mono fun a ha => by
      rw [map_sub,eval_C,sub_eq_zero]
      exact ha.2.2 j hj)
    exact h'.mono fun _ h _ => h
  have hl : dimension T.s ≤ 1 := by
    obtain ⟨a,h,hw,hz⟩ := (he.and (hw'.and T.system.zero)).exists
    exact (T.chart a).dimension_of_cut hz hw.1.target_mem.1.2.1 h
  have hpos := mt (T.dimension_zero_iff_small hu).mp hn
  refine ⟨w,T,by omega,?_⟩
  filter_upwards [hw',he,hh] with a hw he hh
  refine ⟨hw.1,?_⟩
  obtain ⟨A⟩ := exists_chart N.s hw.1.target_mem.1.2.1
  have heq := (N.chart a).prime_eq_at_regular A hw.1.source_mem.1.2.2 hw.1.target_mem.2
  change (N.chart a).prime ≤ _
  rw [← heq]
  apply A.prime_le hw.1.target_mem.1.2.2 (T.chart a).center_mem
  intro j hj
  have hv : f a (y a) j = 0 := hh.target_mem.1.2.2 _ hj
  simpa only [hv,map_zero,sub_zero] using he j (fun h => hi (h ▸ hj))

end MaximalSystem
end
end ZilberPink.Precision.Locus
