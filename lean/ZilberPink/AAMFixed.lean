import ZilberPink.AAMBands

/-!
# Sharp scope of the fixed-group rectangle premise

Use the entire substitution kernel at every scale.
With unbounded bands and target precisions the premise
is equivalent to a finite coefficient orbit, and even
to pointwise invariance of the normalized state by the
kernel. This does not construct a geometric comparison.
-/

namespace ZilberPink.Trace.Markings

open Filter Set

variable {W F H D T Γ I : Type*} [Group W] [Group F] [TopologicalSpace F] [Group Γ]
    [Fintype D] [DecidableEq D] [Fintype H] [Fintype T] (M : Markings W F H D T Γ) (x : M.State)

omit [Fintype H] in
theorem state_eq_of_unbounded_levels {x y : M.State}
    (h : ∀ n, ∃ m ≥ n, M.level m x = M.level m y) : x = y := by
  apply M.state_ext
  apply pointed_ext
  · apply MonoidHom.ext
    intro a
    ext i j
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    obtain ⟨m,hm,he⟩ := h n
    exact lower_precision hm (congrArg (fun P => P.P a i j) he)
  · funext i
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    obtain ⟨m,hm,he⟩ := h n
    exact lower_precision hm (congrArg (fun P => P.row i) he)

theorem finite_orbit_of_fixed (h : ∀ g : M.kernel, g • x = x) :
    (range (fun g : Γ => coefficient x.full M.e ∘ M.α g⁻¹)).Finite :=
  M.finite_orbit_of_precision x M.kernel le_rfl (fun n => ⟨n,le_rfl,fun g => congrArg (M.level n) (h g)⟩)

variable (hd : (gram (M.ordinary x) M.w M.b).det ≠ 0)
    (hint : ∀ a ∈ tests M.u M.w, ∃ c : ℤ, coefficient (M.ordinary x) M.e a = c)

include hd hint

theorem fixed_of_rectangles {l : Filter I} [l.NeBot] {s q : I → ℕ} {r : I → ℝ}
    (hq : Tendsto q l atTop) (hr : Tendsto r l atTop) {δ : ℝ} (hδ : 0 < δ)
    (hlarge : ∀ᶠ i in l, 1 ≤ s i ∧ δ * r i ≤ (s i : ℝ))
    (hc : M.RectangleHypothesis (fun _ : I => MonoidHom.id M.kernel) x l s q r) :
    ∀ g : M.kernel, g • x = x := by
  have he := M.eventual_congruence_of_rectangles _ x l hd hint s q r hr δ hδ hlarge hc
  intro g
  apply M.state_eq_of_unbounded_levels
  intro n
  obtain ⟨i,hi,hm⟩ := (he.and (hq.eventually (eventually_ge_atTop n))).exists
  exact ⟨q i,hm,hi g⟩

theorem rectangles_iff_finite_orbit {l : Filter I} [l.NeBot] {s q : I → ℕ} {r : I → ℝ}
    (hq : Tendsto q l atTop) (hr : Tendsto r l atTop) {δ : ℝ} (hδ : 0 < δ)
    (hlarge : ∀ᶠ i in l, 1 ≤ s i ∧ δ * r i ≤ (s i : ℝ)) :
    M.RectangleHypothesis (fun _ : I => MonoidHom.id M.kernel) x l s q r ↔
      (range (fun g : Γ => coefficient x.full M.e ∘ M.α g⁻¹)).Finite := by
  refine ⟨fun h => M.finite_orbit_of_fixed x (M.fixed_of_rectangles x hd hint hq hr hδ hlarge h),fun h => ?_⟩
  apply M.rectangles_of_finite _ x h _ q r
  refine tendsto_atTop.mpr fun n => ?_
  filter_upwards [hr.eventually (eventually_ge_atTop ((n : ℝ) / δ)),hlarge] with i hi hs
  have he : (n : ℝ) ≤ s i := ((div_le_iff₀ hδ).mp hi).trans (by rw [mul_comm]; exact hs.2)
  exact_mod_cast he

omit hd hint in
/-- A single choice of scales sufficient for the fixed-group equivalence. -/
def KernelRectangles : Prop :=
  M.RectangleHypothesis (fun _ : ℕ => MonoidHom.id M.kernel) x atTop id id (fun i => (i : ℝ))

theorem kernelRectangles_iff_finite :
    M.KernelRectangles x ↔ (range (fun g : Γ => coefficient x.full M.e ∘ M.α g⁻¹)).Finite :=
  M.rectangles_iff_finite_orbit x hd hint tendsto_id tendsto_natCast_atTop_atTop (δ := 1) zero_lt_one
    ((eventually_ge_atTop 1).mono fun _ hi => ⟨hi,by simp⟩)

theorem finite_orbit_iff_fixed :
    (range (fun g : Γ => coefficient x.full M.e ∘ M.α g⁻¹)).Finite ↔ ∀ g : M.kernel, g • x = x := by
  refine ⟨fun h => ?_,M.finite_orbit_of_fixed x⟩
  exact M.fixed_of_rectangles x hd hint tendsto_id tendsto_natCast_atTop_atTop (δ := 1) zero_lt_one
    ((eventually_ge_atTop 1).mono fun _ hi => ⟨hi,by simp⟩) ((M.kernelRectangles_iff_finite x hd hint).mpr h)

theorem finite_orbit_iff_all_levels :
    (range (fun g : Γ => coefficient x.full M.e ∘ M.α g⁻¹)).Finite ↔
      ∀ m (g : M.kernel), M.level m (g • x) = M.level m x := by
  rw [M.finite_orbit_iff_fixed x hd hint]
  exact ⟨fun h m g => congrArg (M.level m) (h g),
    fun h g => M.state_eq_of_unbounded_levels (fun n => ⟨n,le_rfl,h n g⟩)⟩

end ZilberPink.Trace.Markings
