import ZilberPink.GlobalCounts.TensorCount
import ZilberPink.ModelConjugation.Orbits
import ZilberPink.MovingPeriods.Isolated

/-!
# Counting short witnesses on part of a conjugacy orbit

A finite set of conjugates can be used without a bound on
the size of the entire orbit. We fix a field across the family.
For an infinite orbit the member being counted must be in the
finite set. For a finite orbit it need not be.
-/

namespace ZilberPink.Coordinates.ModelConjugation
open Set GradingProjector PointSeparator LinearDegree
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (z : B.X)
local notation "G" => lieSpace (V.rational_genericGroup B.smooth z)
local notation "Var" => Subvariety B.X

/-- The orbit may contain many other members outside the input.
The degree is summed only over the distinct selected conjugates. -/
def ShortConjugates (D : Set B.X) (S : Finset ℂ) (b A k : ℕ) (Y : Var) : Prop :=
  ∃ E : Finset Var, E.Nonempty ∧ (Y ∈ E ∨ (orbit B S Y).Finite) ∧
    ∀ Z ∈ E, Z ∈ orbit B S Y ∧ Z ∈ inside D ∧ ∃ s : ℤ,
      ShortMember V z G b ((1 + A) * (1 + E.sum (degree B))^k) Z s ∧
      ∀ T ∈ inside D, Z < T → s < V.data.e T + sdim Z

/-- A global finiteness result for arbitrary pure weight and closed
input, without stability of Hodge groups under field automorphisms. -/
theorem finite_shortConjugates {D : Set B.X} (hD : IsClosed D) (S : Finset ℂ) (b A k : ℕ) :
    {Y | ShortConjugates V z D S b A k Y}.Finite := by
  classical
  let hG := V.rational_genericGroup B.smooth z
  obtain ⟨C, e, hC⟩ := cost_of_short V z (GradingLie.rational_lie hG) (GradingLie.closed_lie hG) b
  let F := {Y : Var | ∃ E : Finset Var, Y ∈ E ∧ ∀ Z ∈ E,
    Z ∈ optima V.data.e (inside D) ∧ memberCost V D Z ≤ C * (1 + A)^e * (1 + E.sum (degree B))^(k * e)}
  have hf : F.Finite := finite_degree_packets (degree_separation V hD) _ _
  let T := {Z ∈ F | (orbit B S Z).Finite}
  have ht : T.Finite := hf.subset fun _ h => h.1
  refine (hf.union (ht.biUnion (fun Z hZ => hZ.2))).subset ?_
  rintro Y ⟨E, hn, hx, hE⟩
  have he : (E : Set Var) ⊆ F := by
    intro Z hZ
    refine ⟨E, hZ, fun T hT => ?_⟩
    obtain ⟨_, hi, s, hs, hd⟩ := hE T hT
    have h := hC _ (Nat.one_le_iff_ne_zero.mpr (by positivity)) T s hs D hd
    exact ⟨h.optimal hi, h.cost.trans_eq (by rw [mul_pow, pow_mul, mul_assoc])⟩
  rcases hx with hx | hx
  · exact Or.inl (he hx)
  obtain ⟨Z, hZ⟩ := hn
  have hz := orbit_eq (hE Z hZ).1
  refine Or.inr (mem_iUnion₂.mpr ⟨Z, ⟨he hZ, hz.symm ▸ hx⟩, ?_⟩)
  rw [hz]
  exact orbit_self S Y

end
end ZilberPink.Coordinates.ModelConjugation

namespace ZilberPink.Coordinates.BKU
open Set RankSections ModelConjugation PointSeparator LinearDegree
open private optimal_drop from ZilberPink.MovingPeriods.Isolated
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (z : B.X)
local notation "G" => lieSpace (V.rational_genericGroup B.smooth z)
local notation "D" => whole B.X

/-- Only the chosen conjugates need a witness. They may use
different tensors, paths and formats. The common upper bound
on rank is the base defect minus one. -/
def ShortOrbitEstimate : Prop :=
  ∃ (S : Finset ℂ) (b A k : ℕ), ∀ x, V.pointOrbitRank x < V.data.e D →
    ∃ E : Finset (Subvariety B.X), E.Nonempty ∧ (point x ∈ E ∨ (orbit B S (point x)).Finite) ∧
      ∀ Z ∈ E, Z ∈ orbit B S (point x) ∧ ShortMember V z G b ((1 + A) * (1 + E.card)^k) Z (V.data.e D - 1)

theorem shortOrbitEstimate_iff (ho : OnlyPointDrops V) :
    ShortOrbitEstimate V z ↔ {x : B.X | V.pointOrbitRank x < V.data.e D}.Finite := by
  classical
  let U := {x : B.X | V.pointOrbitRank x < V.data.e D}
  constructor
  · rintro ⟨S, b, A, k, h⟩
    have hi : Function.Injective (point : B.X → Subvariety B.X) := by
      intro x y hxy
      exact show x ∈ (point y : Set B.X) from hxy ▸ (show x ∈ (point x : Set B.X) from rfl)
    refine ((finite_shortConjugates V z (whole B.X).isClosed S b A k).preimage hi.injOn).subset ?_
    intro x hx
    obtain ⟨E, hn, he, hs⟩ := h x hx
    refine ⟨E, hn, he, fun Z hZ => ?_⟩
    have hm : E.card ≤ E.sum (degree B) := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum (fun Y _ => (degree_spec B Y).2)
    obtain ⟨hG, hZ⟩ := hs Z hZ
    refine ⟨hG, le_whole Z, _, hZ.mono (by gcongr) le_rfl, fun T _ hl => ?_⟩
    have hh := sdim_strictMono B.smooth.1 hl
    have hz : 0 ≤ sdim Z := Int.natCast_nonneg _
    have ht := ho T (hz.trans_lt hh)
    omega
  intro hf
  letI : Finite ↥U := hf.to_subtype
  obtain ⟨b, hb⟩ := exists_shortMember V z
  choose H hH using fun x : ↥U => hb (point x.val)
  obtain ⟨A, hA⟩ := Finite.exists_le H
  refine ⟨∅, b, A, 0, fun x hx => ⟨{point x}, Finset.singleton_nonempty _, Or.inl (by simp), ?_⟩⟩
  intro Z hZ
  rw [Finset.mem_singleton.mp hZ, pow_zero, mul_one]
  refine ⟨orbit_self _ _, (hH ⟨x, hx⟩).mono ((hA ⟨x, hx⟩).trans (by omega)) ?_⟩
  rw [Variation.domain_point]
  exact Int.le_sub_one_of_lt hx

/-- This is a reduction to a single open arithmetic estimate.
Neither the estimate nor the general conjecture is proved here. -/
theorem conjecture_iff_short_orbits : Conjecture ↔
    ∀ (B : ModelObj) (W : WeightedVariation B.M 0) (z : B.X), ArithmeticSamples.Moving W z →
      (∀ y, ∀ e ∈ W.V.monodromyGroup y, e.Principal 4) → OnlyPointDrops W.V →
      ShortOrbitEstimate W.V z := by
  constructor
  · intro h B W z _ _ ho
    refine (shortOrbitEstimate_iff W.V z ho).mpr ((W.V.finite_maximalDropsIn (h.optima W.V) (whole B.X)).subset ?_)
    intro x hx
    refine ⟨mem_univ _, ?_, fun Z _ hz hl => ?_⟩
    · rwa [Variation.source_defect_point]
    by_contra he
    have hi : point x < Z := lt_of_le_of_ne (singleton_subset_iff.mpr hz) (Ne.symm he)
    exact hl.not_ge (ho Z ((B.point_dim x).symm.trans_lt (sdim_strictMono B.smooth.1 hi)))
  intro h
  apply conjecture_iff_isolated_moving.mpr
  intro B W z hw hp ho hd
  have hf := (shortOrbitEstimate_iff W.V z ho).mp (h B W z hw hp ho)
  have ht : optimalPoints W.V (whole B.X) ⊆ {x : B.X | W.V.pointOrbitRank x < W.V.data.e (whole B.X)} := by
    intro x hx
    have hi := (optimal_drop W.V hw.2.2.2.2.1 x hx).2
    rwa [Variation.source_defect_point] at hi
  obtain ⟨x, _, hx⟩ := (W.V.domain_isGreatest (whole B.X)).1
  have hi : W.V.pointOrbitRank x < W.V.data.e (whole B.X) := closure_minimal ht hf.isClosed (hd x)
  rw [hx, Variation.source_defect_sdim] at hi
  have := hw.2.2.2.2.1
  omega

end
end ZilberPink.Coordinates.BKU
