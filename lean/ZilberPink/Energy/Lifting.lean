import ZilberPink.Energy.Mass
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.FieldSimp

/-!
# Quantitative lifting from the local estimates (§3.3)

The group actions model continuation on the complex and reduced characters.
The finite cover has degree bounded by `b.d`. `PathEstimates` isolates the
analytic and geometric inputs still required on that cover. In particular
it does not assume a bound for the number of complex branches.
-/

namespace ZilberPink.Energy

/-- Cover degree, number of base punctures, base size parameter, fiber height
multiplier, and energy at the marked lift. Upper bounds may be used for the
first four entries. -/
structure Parameters where
  d : ℝ
  p : ℝ
  K : ℝ
  h : ℝ
  E : ℝ
  hd : 1 ≤ d
  hp : 1 ≤ p
  hK : 1 ≤ K
  hh : 1 ≤ h
  hE : 0 < E

/-- Uniform constants of the depth condition, trace estimate, mass upper
bound, disk count, and adjacent-average estimate. -/
structure Constants where
  depth : ℝ
  trace : ℝ
  upper : ℝ
  count : ℝ
  step : ℝ
  depth_pos : 0 < depth
  trace_pos : 0 < trace
  upper_pos : 0 < upper
  count_pos : 0 < count
  step_pos : 0 < step

/-- Constant `C₄` in (branch-obstruction). -/
noncomputable def Constants.obstruction (c : Constants) : ℝ :=
  16 * c.step ^ 2 * c.count ^ 2 * c.upper / (Real.log 2) ^ 2

/-- Multiplier for the common depth and energy cutoff. -/
noncomputable def Constants.multiplier (c : Constants) : ℝ :=
  max 1 (max c.depth (1 + 2 * c.obstruction))

/-- Constant multiplying the single-family precision bound. -/
noncomputable def Constants.precision (c : Constants) : ℝ :=
  c.trace * c.multiplier * Real.sqrt c.multiplier

/-- The quantity `X` of the single-family criterion. -/
noncomputable def Parameters.X (b : Parameters) : ℝ :=
  b.d ^ 3 * b.p ^ 3 * b.K ^ 2 / weight b.E

theorem Parameters.X_formula (b : Parameters) :
    b.X = b.d ^ 3 * b.p ^ 3 * b.K ^ 2 * (1 + 4 * b.E) ^ 3 / b.E := by
  rw [Parameters.X, weight, div_div_eq_mul_div]

theorem Parameters.X_bounds (b : Parameters) :
    b.K ≤ b.X ∧ 1 + 8 * b.E ≤ b.X := by
  have hE := b.hE
  have hK := b.hK
  have hd := b.hd
  have hp := b.hp
  have h₁ : b.K ≤ b.d ^ 3 * b.p ^ 3 * b.K ^ 2 := by
    calc
      _ ≤ b.K ^ 2 := by nlinarith
      _ = 1 ^ 3 * 1 ^ 3 * b.K ^ 2 := by ring
      _ ≤ _ := by gcongr
  have h₂ : 1 + 8 * b.E ≤ (1 + 4 * b.E) ^ 3 / b.E := by
    apply (le_div_iff₀ hE).2
    nlinarith [pow_nonneg hE.le 3]
  rw [b.X_formula, mul_div_assoc]
  constructor
  · calc
      b.K = b.K * 1 := by ring
      _ ≤ _ := mul_le_mul h₁ (by linarith) (by norm_num) (by positivity)
  · calc
      1 + 8 * b.E = 1 * (1 + 8 * b.E) := by ring
      _ ≤ _ := mul_le_mul (hK.trans h₁) h₂ (by positivity) (by positivity)

theorem Parameters.X_one_le (b : Parameters) : 1 ≤ b.X := b.hK.trans b.X_bounds.1

/-- Combining the Laplacian mass estimates gives (branch-obstruction). -/
theorem branch_obstruction (c : Constants) (b : Parameters) {T A I : ℝ}
    (s : DiskChain b.E I c.step)
    (hcount : (s.last + 1 : ℕ) ≤ c.count * b.d * b.p * b.K)
    (hupper : I ≤ c.upper * b.d * b.p * (T⁻¹ + A⁻¹)) :
    weight b.E ≤ c.obstruction * b.d ^ 3 * b.p ^ 3 * b.K ^ 2 * (T⁻¹ + A⁻¹) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hI := s.mass_nonneg b.hE
  have h := s.mass_lower b.hE c.step_pos.le
  have h' : (Real.log 2) ^ 2 * weight b.E ≤
      16 * c.step ^ 2 * (c.count * b.d * b.p * b.K) ^ 2 *
        (c.upper * b.d * b.p * (T⁻¹ + A⁻¹)) := by
    refine h.trans ?_
    gcongr
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hl)).1
  calc
    _ ≤ _ := h'
    _ = _ := by unfold Constants.obstruction; field_simp

/-- The three admissibility conditions in §3.3. -/
structure Admissible (c : Constants) (b : Parameters) (m T A : ℝ) : Prop where
  depth : c.depth * b.K ≤ T
  cutoff : 1 + 8 * b.E ≤ A
  traces : c.trace * b.h * T * Real.sqrt A < m

theorem admissible_of_precision (c : Constants) (b : Parameters) {m : ℝ}
    (hm : c.precision * b.h * b.X * Real.sqrt b.X < m) :
    Admissible c b m (c.multiplier * b.X) (c.multiplier * b.X) := by
  have hc : 1 ≤ c.multiplier := le_max_left _ _
  have hd : c.depth ≤ c.multiplier := (le_max_left _ _).trans (le_max_right _ _)
  have hK := b.hK
  have hX := b.X_one_le
  refine ⟨mul_le_mul hd b.X_bounds.1 (by linarith) (by linarith), ?_, ?_⟩
  · exact b.X_bounds.2.trans (by nlinarith)
  · rw [Real.sqrt_mul (by linarith : 0 ≤ c.multiplier)]
    unfold Constants.precision at hm
    convert hm using 1
    ring

/-- The common cutoff makes a moved branch impossible. -/
theorem obstruction_fails (c : Constants) (b : Parameters) :
    c.obstruction * b.d ^ 3 * b.p ^ 3 * b.K ^ 2 *
        ((c.multiplier * b.X)⁻¹ + (c.multiplier * b.X)⁻¹) < weight b.E := by
  have hc : 1 ≤ c.multiplier := le_max_left _ _
  have hc' : 1 + 2 * c.obstruction ≤ c.multiplier :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hw := weight_pos b.hE
  have hx : 0 < b.X := zero_lt_one.trans_le b.X_one_le
  have he : b.d ^ 3 * b.p ^ 3 * b.K ^ 2 = b.X * weight b.E :=
    (div_mul_cancel₀ _ hw.ne').symm
  calc
    _ = (2 * c.obstruction) * (b.d ^ 3 * b.p ^ 3 * b.K ^ 2) /
        (c.multiplier * b.X) := by ring
    _ = (2 * c.obstruction / c.multiplier) * weight b.E := by
      rw [he]
      field_simp
    _ < 1 * weight b.E :=
      mul_lt_mul_of_pos_right ((div_lt_one (by linarith)).2 (by linarith)) hw
    _ = _ := one_mul _

variable {G V W : Type*} [Group G] [MulAction G V] [MulAction G W]

/-- Geometric input on the finite cover. `generates` is the assertion
about the Schreier loops. For every admissible cutoff, a generator which
changes the branch supplies a doubling subarc and the estimates on its
chain and on the tested mass. No assumption is made on other words. -/
structure PathEstimates (c : Constants) (b : Parameters) (m : ℝ)
    (S : Set G) (H : Subgroup G) (x : V) : Prop where
  generates : Subgroup.closure S = H
  moved : ∀ T A, Admissible c b m T A → ∀ g ∈ S, g • x ≠ x →
    ∃ (I : ℝ) (s : DiskChain b.E I c.step),
      (s.last + 1 : ℕ) ≤ c.count * b.d * b.p * b.K ∧
      I ≤ c.upper * b.d * b.p * (T⁻¹ + A⁻¹)

/-- The explicit precision `m > C h X √X` forces the whole finite-cover
group to fix the complex branch. -/
theorem stabilizer_of_precision {c : Constants} {b : Parameters} {m : ℝ}
    {S : Set G} {H : Subgroup G} {x : V}
    (hpath : PathEstimates c b m S H x)
    (hm : c.precision * b.h * b.X * Real.sqrt b.X < m) :
    H ≤ MulAction.stabilizer G x := by
  rw [← hpath.generates, Subgroup.closure_le]
  intro g hg
  change g • x = x
  by_contra hn
  obtain ⟨I, s, hs, hu⟩ := hpath.moved _ _ (admissible_of_precision c b hm) g hg hn
  exact (not_le_of_gt (obstruction_fails c b)) (branch_obstruction c b s hs hu)

/-- Orbit cardinality alone could vanish on an infinite orbit. We prove
finiteness as well as the cardinality inequality. -/
theorem finite_orbit_of_stabilizer {x : V} {y : W}
    (hy : (MulAction.orbit G y).Finite)
    (hle : MulAction.stabilizer G y ≤ MulAction.stabilizer G x) :
    (MulAction.orbit G x).Finite ∧ (MulAction.orbit G x).ncard ≤ (MulAction.orbit G y).ncard := by
  have hp : 0 < (MulAction.orbit G y).ncard :=
    (Set.ncard_pos hy).2 ⟨y, MulAction.mem_orbit_self y⟩
  have hd := Subgroup.index_dvd_of_le hle
  rw [MulAction.index_stabilizer, MulAction.index_stabilizer] at hd
  exact ⟨Set.finite_of_ncard_ne_zero (ne_zero_of_dvd_ne_zero hp.ne' hd), Nat.le_of_dvd hp hd⟩

/-- Exact reduced-cover degree, expressed by the stabilizer index. -/
theorem cover_degree (dIn : ℕ) (y : W) :
    dIn * (MulAction.stabilizer G y).index = dIn * (MulAction.orbit G y).ncard := by
  rw [MulAction.index_stabilizer]

/-- Single-family conclusion for a finite reduced orbit. -/
theorem lifting_of_precision {c : Constants} {b : Parameters} {m : ℝ}
    {S : Set G} {x : V} {y : W}
    (hy : (MulAction.orbit G y).Finite)
    (hpath : PathEstimates c b m S (MulAction.stabilizer G y) x)
    (hm : c.precision * b.h * b.X * Real.sqrt b.X < m) :
    MulAction.stabilizer G y ≤ MulAction.stabilizer G x ∧
    (MulAction.orbit G x).Finite ∧ (MulAction.orbit G x).ncard ≤ (MulAction.orbit G y).ncard := by
  have h := stabilizer_of_precision hpath hm
  exact ⟨h, finite_orbit_of_stabilizer hy h⟩

end ZilberPink.Energy
