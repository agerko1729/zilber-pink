import ZilberPink.Energy.Arc
import ZilberPink.Energy.Schreier
import ZilberPink.Energy.Subpower
import ZilberPink.Energy.Transport
import ZilberPink.Energy.Words
import Mathlib.Data.ZMod.Basic

/-!
# Lifting an integral character in §3.3

`G` acts on the sheets of the initial parameter cover through its action
on cosets of `J`. Only `J` must act on the fiber group `F`. The reduced
cover uses the stabilizer in `J` of the actual trace function modulo
`2^m`. This module joins the algebraic and analytic deductions.
-/

namespace ZilberPink.Energy

open Set MeasureTheory MulAction

variable {G F : Type*} [Group G] [Group F]
variable (J : Subgroup G) [MulDistribMulAction J F]

/-- Reduction of the integral character at precision `m`. -/
def reduce (m : ℕ) (χ : TraceFunction F ℤ) : TraceFunction F (ZMod (2 ^ m)) :=
  ⟨fun z => (χ.val z : ZMod (2 ^ m))⟩

theorem reduce_smul (m : ℕ) (χ : TraceFunction F ℤ) (g : J) :
    reduce m (g • χ) = g • reduce m χ := rfl

/-- Based group of the reduced-character cover. -/
def reducedStabilizer (m : ℕ) (χ : TraceFunction F ℤ) : Subgroup J :=
  stabilizer J (reduce m χ)

/-- Characters above the marked lift on the reduced cover. -/
def branches (m : ℕ) (χ : TraceFunction F ℤ) : Set (TraceFunction F ℤ) :=
  {v | ∃ g ∈ reducedStabilizer J m χ, g • χ = v}

theorem mem_branches (m : ℕ) (χ : TraceFunction F ℤ) : χ ∈ branches J m χ :=
  ⟨1, (reducedStabilizer J m χ).one_mem, one_smul _ _⟩

theorem reduced_eq {m : ℕ} {χ u : TraceFunction F ℤ} (hu : u ∈ branches J m χ) :
    reduce m u = reduce m χ := by
  obtain ⟨g, hg, rfl⟩ := hu
  exact (reduce_smul J m χ g).trans hg

/-- Degree of the two-stage parameter cover. -/
theorem reduced_index (m : ℕ) (χ : TraceFunction F ℤ) :
    ((reducedStabilizer J m χ).map J.subtype).index =
      J.index * (orbit J (reduce m χ)).ncard := by
  rw [Subgroup.index_map_subtype, reducedStabilizer, index_stabilizer, mul_comm]

variable {r : ℕ}

/-- Every branch is the integral trace of a representation of the same
rank. We precompose the original representation by inverse transport. -/
theorem branch_representation {m : ℕ} {χ u : TraceFunction F ℤ}
    (ρ : F →* Matrix (Fin r) (Fin r) ℂ) (hρ : ∀ z, Matrix.trace (ρ z) = (χ.val z : ℂ))
    (hu : u ∈ branches J m χ) :
    ∃ τ : F →* Matrix (Fin r) (Fin r) ℂ, ∀ z, Matrix.trace (τ z) = (u.val z : ℂ) := by
  obtain ⟨g, _, rfl⟩ := hu
  exact ⟨ρ.comp (MulDistribMulAction.toMonoidHom F g⁻¹), fun z => hρ (g⁻¹ • z)⟩

/-- Local geometric input from the paper, at the level of measured charts.
The first alphabet is on the base and the second is on the marked fiber.
`size` combines the height and energy-trace estimates at the marked fiber.
`chain` requires both the local disk estimates and the global cutoff bounds
whenever a short loop contains a doubling subarc. These geometric inputs
are not supplied by the formalization. -/
structure FamilyData (Ω : Type*) [MeasurableSpace Ω] (S : Set G) (m r : ℕ)
    (χ : TraceFunction F ℤ) (b : Parameters) (c : Constants) where
  baseGen : Submonoid.closure S = ⊤
  baseInv : ∀ t ∈ S, t⁻¹ ∈ S
  baseIndex : J.index ≠ 0
  reducedFinite : (orbit J (reduce m χ)).Finite
  degree : (J.index * (orbit J (reduce m χ)).ncard : ℕ) ≤ b.d
  fiberAlphabet : Set F
  fiberGen : Submonoid.closure fiberAlphabet = ⊤
  rep : F →* Matrix (Fin r) (Fin r) ℂ
  trace_eq : ∀ z, Matrix.trace (rep z) = (χ.val z : ℂ)
  e : TraceFunction F ℤ → ℝ
  marked : e χ = b.E
  path : J → ℝ → ℝ
  lifted : ∀ g ∈ coverLoops S J (reducedStabilizer J m χ),
    ContinuousOn (path g) (Icc 0 1) ∧ path g 0 = e χ ∧ path g 1 = e (g • χ)
  C : ℝ
  C_nn : 0 ≤ C
  depth : 1 ≤ c.depth
  precision : traceMultiplier C ≤ c.trace
  size : ∀ T A, Admissible c b m T A → ∀ v ∈ branches J m χ, ∀ w : List F,
    (∀ z ∈ w, z ∈ fiberAlphabet) → w.length ≤ 2 * r ^ 2 →
    Real.log (1 + |(v.val w.prod : ℝ)|) ≤ C * b.h * (1 + 4 * T) * (1 + Real.sqrt (e v))
  R : ℝ
  P : ℝ
  U : ℝ
  V : ℝ
  L : ℝ
  R_nn : 0 ≤ R
  L_nn : 0 ≤ L
  step : R * P = c.step
  upper : max U (2 * V * L) ≤ c.upper
  chain : ∀ T A, Admissible c b m T A → ∀ g ∈ coverLoops S J (reducedStabilizer J m χ),
    ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 → path g s = b.E → path g t = 2 * b.E →
    (∀ z ∈ Icc s t, path g z ∈ Icc b.E (2 * b.E)) →
    ∃ w : MeasuredChain Ω b.E R P, (w.last + 1 : ℕ) ≤ c.count * b.d * b.p * b.K ∧
      Nonempty (CutoffEstimate Ω (b.d * b.p) T A U V L (∫ y, w.test y ∂w.lap))

variable {J} {Ω : Type*} [MeasurableSpace Ω] {S : Set G} {m : ℕ}
variable {χ : TraceFunction F ℤ} {b : Parameters} {c : Constants}

theorem FamilyData.unique (u : FamilyData J Ω S m r χ b c)
    {T A : ℝ} (hadm : Admissible c b m T A) :
    Set.Subsingleton {v : branches J m χ | u.e v.val ≤ 2 * A} := by
  classical
  let V := branches J m χ
  have hreps (v : V) := branch_representation J u.rep u.trace_eq v.property
  choose reps hrep using hreps
  have hi : Function.Injective (fun v : V => v.val.val) := by
    intro v w h
    apply Subtype.ext
    ext z
    exact congrFun h z
  have hm (v w : V) (z : F) : Int.ModEq (2 ^ m) (v.val.val z) (w.val.val z) := by
    have he := (reduced_eq J v.property).trans (reduced_eq J w.property).symm
    have hf := congrArg (fun t => t.val z) he
    have hh := (ZMod.intCast_eq_intCast_iff (v.val.val z) (w.val.val z) (2 ^ m)).1 hf
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh
  have hT : 1 ≤ T := (one_le_mul_of_one_le_of_one_le u.depth b.hK).trans hadm.depth
  have hA : 1 ≤ A := by linarith [hadm.cutoff, b.hE]
  have hp : traceMultiplier u.C * b.h * T * Real.sqrt A < m := by
    have hh := b.hh
    refine lt_of_le_of_lt ?_ hadm.traces
    gcongr
    exact u.precision
  exact low_energy_unique u.fiberGen reps (fun v : V => v.val.val) (fun v => u.e v.val)
    hrep hi hm u.C_nn b.hh hT hA hp (fun v => u.size T A hadm v.val v.property)

theorem FamilyData.estimates (u : FamilyData J Ω S m r χ b c) :
    PathEstimates c b m (coverLoops S J (reducedStabilizer J m χ))
      (reducedStabilizer J m χ) χ := by
  classical
  let V := branches J m χ
  let K := reducedStabilizer J m χ
  let start : V := ⟨χ, mem_branches J m χ⟩
  let finish : J → V := fun g => if hg : g ∈ K then ⟨g • χ, g, hg, rfl⟩ else start
  have hf (g : J) (hg : g ∈ coverLoops S J K) : (finish g).val = g • χ := by
    simp only [finish, dif_pos hg.1]
  have hK : K.index ≠ 0 := by
    rw [show K = stabilizer J (reduce m χ) from rfl, index_stabilizer]
    exact ((Set.ncard_pos u.reducedFinite).2 ⟨_, mem_orbit_self _⟩).ne'
  have hgen := coverLoops_generate S J K u.baseIndex hK u.baseGen u.baseInv
  refine pathEstimates_of_subarcs (Ω := Ω) start Subtype.val finish (fun v => u.e v.val)
    u.path u.marked hf ?_ (fun _ _ ha => u.unique ha) hgen u.R_nn u.L_nn u.step u.upper u.chain
  intro g hg
  change ContinuousOn (u.path g) (Icc 0 1) ∧
    u.path g 0 = u.e χ ∧ u.path g 1 = u.e (finish g).val
  rw [hf g hg]
  exact u.lifted g hg

/-- Single-family lifting for the actual integral character and its
reduction. The stabilizers and hence the two orbit sizes are equal. -/
theorem FamilyData.lift (u : FamilyData J Ω S m r χ b c)
    (hp : c.precision * b.h * b.X * Real.sqrt b.X < m) :
    reducedStabilizer J m χ = stabilizer J χ ∧
      (orbit J χ).Finite ∧ (orbit J χ).ncard = (orbit J (reduce m χ)).ncard := by
  obtain ⟨hle, hfin, _⟩ := lifting_of_precision u.reducedFinite u.estimates hp
  have he : reducedStabilizer J m χ = stabilizer J χ := by
    refine le_antisymm hle ?_
    intro g hg
    change g • reduce m χ = reduce m χ
    rw [← reduce_smul, show g • χ = χ from hg]
  refine ⟨he, hfin, ?_⟩
  rw [← index_stabilizer, ← he, reducedStabilizer, index_stabilizer]

/-- The special case of §7.1 where loops on the approximating curve
already fix the reduced character. -/
theorem FamilyData.fixed_of_reduced_fixed (u : FamilyData J Ω S m r χ b c)
    (hp : c.precision * b.h * b.X * Real.sqrt b.X < m)
    (hfixed : ∀ g : J, g • reduce m χ = reduce m χ) :
    ∀ g : J, g • χ = χ := by
  intro g
  change g ∈ stabilizer J χ
  rw [← (u.lift hp).1]
  exact hfixed g

open Filter Asymptotics

/-- Sequence form of the character-lifting result, conditional on
`FamilyData` at all sufficiently large indices. The base groups, fiber
groups, measures and rank-`r` representations may all vary. -/
theorem eventual_character_lifting {ι : Type*} {l : Filter ι} {m' : ι → ℕ} {D : ι → ℝ}
    {G' F' Ω' : ι → Type*} [∀ i, Group (G' i)] [∀ i, Group (F' i)]
    [∀ i, MeasurableSpace (Ω' i)] (J' : (i : ι) → Subgroup (G' i))
    [∀ i, MulDistribMulAction (J' i) (F' i)]
    {S' : (i : ι) → Set (G' i)} {χ' : (i : ι) → TraceFunction (F' i) ℤ}
    {b' : ι → Parameters} {C lo hi : ℝ} {n : ℕ}
    (hm : Tendsto (fun i => (m' i : ℝ)) l atTop) (hD : ∀ᶠ i in l, 1 ≤ D i)
    (ho : (fun i => Real.log (D i)) =o[l] (fun i => Real.log (m' i : ℝ)))
    (hC : 0 < C) (hlo : 0 < lo) (hhi : lo ≤ hi)
    (hb : ∀ᶠ i in l, BoundedBy (b' i) (C * D i ^ n) lo hi)
    (hdata : ∀ᶠ i in l, Nonempty (FamilyData (J' i) (Ω' i) (S' i) (m' i) r (χ' i) (b' i) c)) :
    ∀ᶠ i in l, reducedStabilizer (J' i) (m' i) (χ' i) = stabilizer (J' i) (χ' i) ∧
      (orbit (J' i) (χ' i)).Finite ∧
      (orbit (J' i) (χ' i)).ncard = (orbit (J' i) (reduce (m' i) (χ' i))).ncard := by
  filter_upwards [hdata, eventual_precision c hm hD ho hC hlo hhi hb] with i hu hp
  obtain ⟨u⟩ := hu
  exact u.lift hp

end ZilberPink.Energy
