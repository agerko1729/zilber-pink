import ZilberPink.FrozenOneRank
import ZilberPink.MovingPeriods.Frozen
import ZilberPink.CMHeightGrade
import ZilberPink.HodgeHeight.AdditiveSums
import ZilberPink.HodgeHeight.Intersections

/-!
# Three point algebras and their pair projections

Modulo the parabolic the three pair projections determine the
whole algebra. No assumptions on monodromy or maximality of
the point ranks enter this assertion.
-/

namespace ZilberPink.Coordinates.PairGain
open HodgeSum WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ} (U V W : WeightedVariation B.M w) (x : B.X)
local notation "G" => WeightedVariation.V (U.plus (V.plus W))
local notation "P" => parabolicSpace (Variation.label G) (Variation.H G x x)

private theorem joint_off {T : Mat U.r}
    (hv : T ∈ axisLeft U V x) (hw : T ∈ axisLeft U W x) :
    block T (0 : Mat (V.r + W.r)) ∈ (G).pointLieSpace x ⊔ P := by
  have hb := (U.V.polarized x x (U.V.covers x)).basis
  have hg := grade_mem_lie U.V.weight U.V.label (U.V.H x x) hb
  have ht := project_first U V x ((mem_left U V x T).mp hv)
  have hm : GradeProjection.bracket (grade U.V.weight U.V.label (U.V.H x x)) T ∈
      restriction U (V.plus W) x := by
    rw [restriction_plus]
    exact ⟨⟨bracket_mem_derivedSpan hg ht, ideal_left U V x _ hg T hv⟩,
      ⟨bracket_mem_derivedSpan hg ht, ideal_left U W x _ hg T hw⟩⟩
  have hk := GradeProjection.off_mem_of_bracket_mem hb (ideal_restriction U (V.plus W) x _ hg) hm
  have hf := GradeProjection.sub_off_mem_parabolic U.V.weight U.V.label hb T
  have hl := (mem_left U (V.plus W) x _).mp hk.2
  have he := (block_mem_parabolic U.V.label (V.plus W).V.label (U.V.H x x) _ ((V.plus W).V.H x x)
     (0 : Mat (V.plus W).r)).mpr ⟨hf, (parabolicSpace _ _).zero_mem⟩
  let L : Submodule ℂ (Mat (U.r + (V.r + W.r))) := (G).pointLieSpace x
  let F : Submodule ℂ (Mat (U.r + (V.r + W.r))) := P
  let T' := GradeProjection.off U.V.weight U.V.label (U.V.H x x) T
  change block T (0 : Mat (V.r + W.r)) ∈ L ⊔ F
  change block T' (0 : Mat (V.r + W.r)) ∈ L at hl
  change block (T - T') (0 : Mat (V.r + W.r)) ∈ F at he
  apply Submodule.mem_sup.mpr
  refine ⟨_, hl, _, he, ?_⟩
  apply eq_sub_iff_add_eq'.mp
  rw [block_sub, sub_self]

theorem triple_mod_parabolic {A : Mat U.r} {D : Mat V.r} {T : Mat W.r}
    (huv : block A D ∈ (U.plus V).V.pointLieSpace x)
    (huw : block A T ∈ (U.plus W).V.pointLieSpace x)
    (hvw : block D T ∈ (V.plus W).V.pointLieSpace x) :
    block A (block D T) ∈ (G).pointLieSpace x ⊔ P := by
  obtain ⟨C, hC⟩ := lift_right U (V.plus W) x hvw
  have hv : block C D ∈ (U.plus V).V.pointLieSpace x :=
    (congrArg (fun F => block C F ∈ (U.plus V).V.pointLieSpace x)
      ((projLeft V.r W.r).l_eq (project_left D T))).mp
        (retain_left U (V.plus W) x (left_chart V W x) hC)
  have hw : block C T ∈ (U.plus W).V.pointLieSpace x :=
    (congrArg (fun F => block C F ∈ (U.plus W).V.pointLieSpace x)
      ((projRight V.r W.r).l_eq (project_right D T))).mp
        (retain_left U (V.plus W) x (right_chart V W x) hC)
  have huv' : A - C ∈ axisLeft U V x := by
    rw [mem_left, ← sub_self D, ← block_sub]
    exact ((U.plus V).V.pointLieSpace x).sub_mem huv hv
  have huw' : A - C ∈ axisLeft U W x := by
    rw [mem_left, ← sub_self T, ← block_sub]
    exact ((U.plus W).V.pointLieSpace x).sub_mem huw hw
  have h := joint_off U V W x huv' huw'
  have he : block A (block D T) = block (A - C) 0 + block C (block D T) := by
    rw [← sub_eq_iff_eq_add, block_sub, sub_self]
  let L : Submodule ℂ (Mat (U.r + (V.r + W.r))) := (G).pointLieSpace x
  let F : Submodule ℂ (Mat (U.r + (V.r + W.r))) := P
  change block A (block D T) ∈ L ⊔ F
  rw [he]
  exact (L ⊔ F).add_mem h ((show L ≤ L ⊔ F from le_sup_left) hC)

end
end ZilberPink.Coordinates.PairGain

/-! ## Diagonal blocks and their trace duals in three different orders -/

namespace ZilberPink.Coordinates.TripleCut
open Matrix HodgeSum Transvection Dominant FrozenOne
open private left_trace left_entry from ZilberPink.MovingPeriods.Frozen
open private ints from ZilberPink.MovingPeriods.Projectors
noncomputable section
variable {r s t n : ℕ}

abbrev first (X : Mat (r + s)) : Mat r := (projLeft r s).l X
abbrev second (X : Mat (r + s)) : Mat s := (projRight r s).l X

theorem first_block (A : Mat r) (B : Mat s) : first (block A B) = A :=
  (projLeft r s).l_eq (project_left A B)
theorem second_block (A : Mat r) (B : Mat s) : second (block A B) = B :=
  (projRight r s).l_eq (project_right A B)

theorem block_add (A D : Mat r) (B E : Mat s) : block A B + block D E = block (A + D) (B + E) :=
  ((blocks r s).map_add (A, B) (D, E)).symm

theorem block_smul (c : ℂ) (A : Mat r) (B : Mat s) : c • block A B = block (c • A) (c • B) :=
  ((blocks r s).map_smul c (A, B)).symm

theorem trace_block (X : Mat (r + s)) (A : Mat r) (B : Mat s) :
    (X * block A B).trace = (first X * A).trace + (second X * B).trace := by
  rw [show block A B = block A 0 + block 0 B by rw [block_add, add_zero, zero_add],
    mul_add, trace_add, left_trace, right_trace]

theorem integral_block {A : Mat r} {B : Mat s} (ha : FixedSpan.Integral A) (hb : FixedSpan.Integral B) :
    FixedSpan.Integral (block A B) := by
  intro i j
  change block A B i j ∈ ints
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [block_ll, block_lr, block_rl, block_rr]
  · exact ha _ _
  · exact ints.zero_mem
  · exact ints.zero_mem
  · exact hb _ _

theorem integral_first {X : Mat (r + s)} (h : FixedSpan.Integral X) : FixedSpan.Integral (first X) := by
  intro i j
  rw [first, left_entry]
  exact h _ _

theorem integral_second {X : Mat (r + s)} (h : FixedSpan.Integral X) : FixedSpan.Integral (second X) := by
  intro i j
  rw [second, right_entry]
  exact h _ _

/-- Ordered diagonal blocks in the original integral coordinates.
Only the order of the arguments changes between the three cuts. -/
structure Layout (n r s t : ℕ) where
  put : Mat r → Mat s → Mat t → Mat n
  a : Mat n → Mat r
  b : Mat n → Mat s
  c : Mat n → Mat t
  read_a : ∀ X Y Z, a (put X Y Z) = X
  read_b : ∀ X Y Z, b (put X Y Z) = Y
  read_c : ∀ X Y Z, c (put X Y Z) = Z
  zero : put 0 0 0 = 0
  add : ∀ A B C X Y Z, put A B C + put X Y Z = put (A + X) (B + Y) (C + Z)
  sub : ∀ A B C X Y Z, put A B C - put X Y Z = put (A-X) (B-Y) (C-Z)
  smul : ∀ (k : ℂ) X Y Z, k • put X Y Z = put (k • X) (k • Y) (k • Z)
  mul : ∀ A B C X Y Z, put A B C * put X Y Z = put (A * X) (B * Y) (C * Z)
  transpose : ∀ X Y Z, (put X Y Z).transpose = put X.transpose Y.transpose Z.transpose
  map : ∀ (σ : ℂ →+* ℂ) X Y Z, (put X Y Z).map σ = put (X.map σ) (Y.map σ) (Z.map σ)
  trace : ∀ M X Y Z, (M * put X Y Z).trace = (a M * X).trace + (b M * Y).trace + (c M * Z).trace
  integral : ∀ {X Y Z}, FixedSpan.Integral X → FixedSpan.Integral Y → FixedSpan.Integral Z →
    FixedSpan.Integral (put X Y Z)
  split : ∀ {M}, FixedSpan.Integral M → FixedSpan.Integral (a M) ∧ FixedSpan.Integral (b M) ∧ FixedSpan.Integral (c M)

def ordered (r s t : ℕ) : Layout (r + (s + t)) r s t where
  put X Y Z := block X (block Y Z)
  a := first
  b M := first (second M)
  c M := second (second M)
  read_a _ _ _ := first_block _ _
  read_b _ _ _ := by rw [second_block, first_block]
  read_c _ _ _ := by rw [second_block, second_block]
  zero := by rw [block_zero, block_zero]
  add _ _ _ _ _ _ := by rw [block_add, block_add]
  sub _ _ _ _ _ _ := by rw [block_sub, block_sub]
  smul _ _ _ _ := by rw [block_smul, block_smul]
  mul _ _ _ _ _ _ := by rw [block_mul, block_mul]
  transpose _ _ _ := by rw [transpose_blocks, transpose_blocks]
  map _ _ _ _ := by rw [block_map, block_map]
  trace _ _ _ _ := by rw [trace_block, trace_block, add_assoc]
  integral h i j := integral_block h (integral_block i j)
  split h := ⟨integral_first h, integral_first (integral_second h), integral_second (integral_second h)⟩

def Layout.swap (D : Layout n r s t) : Layout n r t s where
  put X Y Z := D.put X Z Y
  a := D.a
  b := D.c
  c := D.b
  read_a _ _ _ := D.read_a ..
  read_b _ _ _ := D.read_c ..
  read_c _ _ _ := D.read_b ..
  zero := D.zero
  add _ _ _ _ _ _ := D.add ..
  sub _ _ _ _ _ _ := D.sub ..
  smul _ _ _ _ := D.smul ..
  mul _ _ _ _ _ _ := D.mul ..
  transpose _ _ _ := D.transpose ..
  map _ _ _ _ := D.map ..
  trace _ _ _ _ := by rw [D.trace, add_right_comm]
  integral h i j := D.integral h j i
  split h := ⟨(D.split h).1, (D.split h).2.2, (D.split h).2.1⟩

def Layout.rotate (D : Layout n r s t) : Layout n s t r where
  put X Y Z := D.put Z X Y
  a := D.b
  b := D.c
  c := D.a
  read_a _ _ _ := D.read_b ..
  read_b _ _ _ := D.read_c ..
  read_c _ _ _ := D.read_a ..
  zero := D.zero
  add _ _ _ _ _ _ := D.add ..
  sub _ _ _ _ _ _ := D.sub ..
  smul _ _ _ _ := D.smul ..
  mul _ _ _ _ _ _ := D.mul ..
  transpose _ _ _ := D.transpose ..
  map _ _ _ _ := D.map ..
  trace _ _ _ _ := by rw [D.trace, add_assoc, add_comm]
  integral h i j := D.integral j h i
  split h := ⟨(D.split h).2.1, (D.split h).2.2, (D.split h).1⟩

end
end ZilberPink.Coordinates.TripleCut

/-!
## Retaining a pair Lie algebra in three diagonal blocks

The complementary block is arbitrary. The lifted subspace is
closed under polarization adjoints and needs no bound on the
projector of the complementary factor.
-/

namespace ZilberPink.Coordinates.TripleCut
open HodgeSum Transvection GradingProjector Matrix
open private adjoint_in_lie from ZilberPink.DriftLieProjection
noncomputable section

variable {r s t n : ℕ} (D : Layout n r s t) (K : Submodule ℂ (Mat (r + s)))

def Layout.space : Submodule ℂ (Mat n) where
  carrier := {X | ∃ A B C, block A B ∈ K ∧ X = D.put A B C}
  zero_mem' := ⟨0, 0, 0, by rw [block_zero]; exact K.zero_mem, D.zero.symm⟩
  add_mem' := by
    rintro _ _ ⟨A, B, C, h, rfl⟩ ⟨X, Y, Z, k, rfl⟩
    exact ⟨_, _, _, (block_add A X B Y) ▸ K.add_mem h k, D.add ..⟩
  smul_mem' := by
    rintro m _ ⟨A, B, C, h, rfl⟩
    exact ⟨_, _, _, (block_smul m A B) ▸ K.smul_mem m h, D.smul ..⟩

theorem Layout.parts {X : Mat n} (hx : X ∈ D.space K) :
    X = D.put (D.a X) (D.b X) (D.c X) ∧ block (D.a X) (D.b X) ∈ K := by
  obtain ⟨A, B, C, h, rfl⟩ := hx
  rw [D.read_a, D.read_b, D.read_c]
  exact ⟨rfl, h⟩

theorem Layout.rational (h : RationalSpace K) : RationalSpace (D.space K) := by
  rintro σ _ ⟨X, Y, Z, hx, rfl⟩
  exact ⟨_, _, _, (block_map X Y σ.toRingHom) ▸ h σ _ hx, D.map σ.toRingHom ..⟩

theorem Layout.closed (h : GradingLie.Closed K) : GradingLie.Closed (D.space K) := by
  rintro _ ⟨A, B, C, ha, rfl⟩ _ ⟨X, Y, Z, hx, rfl⟩
  have hk := h _ ha _ hx
  rw [block_mul, block_mul, block_sub] at hk
  rw [D.mul, D.mul, D.sub]
  exact ⟨_, _, _, hk, rfl⟩

variable {B : ModelObj} {w : ℤ}

def q (U : Variation B.M r) (x : B.X) : Mat r := (U.Q x).map (algebraMap ℚ ℂ)

variable (U V W : WeightedVariation B.M w) (x : B.X)

theorem q_plus : q (U.plus V).V x = block (q U.V x) (q V.V x) :=
  block_map (U.V.Q x) (V.V.Q x) (algebraMap ℚ ℂ)

theorem grade_plus : GradingLie.fiber (U.plus V).V x = block (GradingLie.fiber U.V x) (GradingLie.fiber V.V x) := by
  have he := Legendre.CM.grade_block U.V.weight U.V.label V.V.label
    (U.V.polarized x x (U.V.covers x)).basis (V.V.polarized x x (V.V.covers x)).basis
  exact he.trans (congrArg (fun a => block (GradingLie.fiber U.V x) (grade a V.V.label (V.V.H x x)))
    (U.weight.trans V.weight.symm))

variable (E : Layout n U.r V.r W.r)

abbrev constraint : Submodule ℂ (Mat n) := E.space ((U.plus V).V.pointLieSpace x)

theorem adjoint {T : Mat n} (h : T ∈ constraint U V W x E) :
    let Q := E.put (q U.V x) (q V.V x) (q W.V x)
    ∃ S ∈ constraint U V W x E, Q * S = T.transpose * Q := by
  intro Q
  obtain ⟨A, C, H, ha, rfl⟩ := h
  let G := (U.plus V).V
  obtain ⟨Z, hz, he⟩ := adjoint_in_lie (G.polarized x x (G.covers x)) ha
  have hb : Z = block (first Z) (second Z) := U.V.directSum_lie_block V.V (U.weight.trans V.weight.symm) x hz
  have hh : block (q U.V x * first Z) (q V.V x * second Z) =
      block (A.transpose * q U.V x) (C.transpose * q V.V x) := by
    let M : Mat (U.r + V.r) := q (U.plus V).V x
    let R : Mat (U.r + V.r) := Z
    change M * R = (block A C).transpose * M at he
    rw [show M = block (q U.V x) (q V.V x) from q_plus U V x,
      show R = block (first Z) (second Z) from hb, transpose_blocks, block_mul, block_mul] at he
    exact he
  have h₁ := congrArg first hh
  have h₂ := congrArg second hh
  rw [first_block, first_block] at h₁
  rw [second_block, second_block] at h₂
  let F := q W.V x
  have hu : IsUnit F.det := (W.V.polarized x x (W.V.covers x)).form_unit
  let R := F⁻¹ * (H.transpose * F)
  have h₃ : q W.V x * R = H.transpose * q W.V x := by
    change F * (F⁻¹ * _) = _
    rw [← mul_assoc, mul_nonsing_inv _ hu, one_mul]
  refine ⟨E.put (first Z) (second Z) R, ⟨_, _, _, hb ▸ hz, rfl⟩, ?_⟩
  dsimp only [Q]
  rw [E.transpose, E.mul, E.mul, h₁, h₂, h₃]

end
end ZilberPink.Coordinates.TripleCut

/-! ## Trace projector of a lifted Lie constraint -/

namespace ZilberPink.Coordinates.TripleCut
open Matrix EndHodge GradingProjector HodgeSum Dominant Transvection
open private FrozenOne.trace_projection from ZilberPink.MovingPeriods.Frozen
noncomputable section
variable {B : ModelObj} {w : ℤ} {n : ℕ}
    (U V W : WeightedVariation B.M w) (x : B.X) (D : Layout n U.r V.r W.r) (G : Variation B.M n)
    (hQ : q G x = D.put (q U.V x) (q V.V x) (q W.V x))
    (P : Projector (form (G.Q x)) (subspace (constraint U V W x D)))

include hQ in
/-- The trace pairing is preserved against every test in the
lifted space because its polarization adjoint stays in the space. -/
theorem trace_lift (X : Mat n) {T : Mat n} (ht : T ∈ constraint U V W x D) :
    (act P X * T).trace = (X * T).trace := by
  obtain ⟨A, ha, he⟩ := adjoint U V W x D ht
  rw [← hQ] at he
  exact AdditiveCost.adjoint_trace (G.polarized x x (G.covers x)) P X T ⟨A, ha, he⟩

include hQ in
/-- Read the projector on the constrained pair and on the
unrestricted block separately. -/
theorem projection (X : Mat n) :
    let Y := act P X
    block (D.a Y) (D.b Y) = act ((U.plus V).V.gradingProjector x) (block (D.a X) (D.b X)) ∧
      D.c Y = D.c X := by
  intro Y
  have hY : Y ∈ constraint U V W x D := act_mem P X
  have hT (A : Mat U.r) (E : Mat V.r) (C : Mat W.r) (ha : block A E ∈ (U.plus V).V.pointLieSpace x) :
      (D.a Y * A).trace + (D.b Y * E).trace + (D.c Y * C).trace =
        (D.a X * A).trace + (D.b X * E).trace + (D.c X * C).trace := by
    rw [← D.trace, ← D.trace]
    exact trace_lift U V W x D G hQ P X ⟨_, _, _, ha, rfl⟩
  constructor
  · apply FrozenOne.trace_projection (U.plus V).V x _ _ (D.parts _ hY).2
    intro T ht
    have he : T = block (first T) (second T) := U.V.directSum_lie_block V.V (U.weight.trans V.weight.symm) x ht
    have hm := hT (first T) (second T) 0 (he ▸ ht)
    rw [he]
    have aux (M : Mat n) : (block (D.a M) (D.b M) * block (first T) (second T)).trace =
        (D.a M * first T).trace + (D.b M * second T).trace := by
      rw [trace_block, first_block, second_block]
    simp only [mul_zero, trace_zero, add_zero] at hm
    exact (aux Y).trans (hm.trans (aux X).symm)
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro T
  have hm := hT 0 0 T (by rw [block_zero]; exact Submodule.zero_mem _)
  simpa only [mul_zero, trace_zero, zero_add] using hm

end
end ZilberPink.Coordinates.TripleCut

/-! ## Integral clearing on a lifted pair constraint -/

namespace ZilberPink.Coordinates.TripleCut
open Matrix EndHodge GradingProjector HodgeSum Dominant RationalAdvance
open private integral_matrix integral_act ints from ZilberPink.MovingPeriods.Projectors
noncomputable section
variable {B : ModelObj} {w : ℤ} {n : ℕ} (U V W : WeightedVariation B.M w) (x : B.X)
    (D : Layout n U.r V.r W.r) (G : Variation B.M n)
    (hQ : q G x = D.put (q U.V x) (q V.V x) (q W.V x))
    (hg : GradingLie.fiber G x = D.put (GradingLie.fiber U.V x) (GradingLie.fiber V.V x) (GradingLie.fiber W.V x))

include hQ hg in
/-- The pair denominator itself clears the lifted projector. -/
theorem bounded_lift {N : ℕ} (hN : lieDenominator (B := B) (U.plus V).V (point x) ≤ N) :
    BoundedLie G.weight G.label (G.Q x) (G.H x x) (constraint U V W x D) N := by
  let K := (U.plus V).V
  let L := constraint U V W x D
  have hr : RationalSpace L := D.rational _ (GradingLie.rational_lie (K.markedGroup_rational (K.covers x)))
  have hc : GradingLie.Closed L := D.closed _ (GradingLie.closed_lie (K.markedGroup_rational (K.covers x)))
  have h₁ : GradingLie.fiber G x ∈ L := by
    refine ⟨_, _, _, ?_, hg⟩
    rw [← grade_plus]
    exact grade_mem_lie _ _ _ (K.polarized x x (K.covers x)).basis
  obtain ⟨P, _⟩ := exists_projector_lie (G.polarized x x (G.covers x)) hr hc h₁
  obtain ⟨d, hd, hi, he⟩ := (point_least K x (K.gradingProjector x)).1
  refine ⟨hr, hc, h₁, P, d, hd, he.le.trans hN, integral_matrix fun X hX => ?_⟩
  let Y := act P X
  have hY := D.parts _ (show Y ∈ L from act_mem P X)
  obtain ⟨hk, hc'⟩ := projection U V W x D G hQ P X
  obtain ⟨ha, hb, ht⟩ := D.split hX
  have hpair : FixedSpan.Integral (block ((d:ℂ) • D.a Y) ((d:ℂ) • D.b Y)) := by
    rw [← block_smul, hk]
    exact integral_act hi (integral_block ha hb)
  have hleft := integral_first hpair
  have hright := integral_second hpair
  rw [first_block] at hleft
  rw [second_block] at hright
  change FixedSpan.Integral ((d:ℂ) • Y)
  rw [hY.1, D.smul, hc']
  exact D.integral hleft hright (fun i j => ints.mul_mem ⟨d, rfl⟩ (ht i j))

end
end ZilberPink.Coordinates.TripleCut

/-!
## Pair constraints for a triple

Each constraint is bounded by the corresponding pair denominator.
Their intersection agrees with the triple in the directions needed
to estimate the orbit dimension.
-/

namespace ZilberPink.Coordinates.TripleCut
open HodgeSum WeightedVariation GradingProjector RationalAdvance
noncomputable section
variable {B : ModelObj} {w : ℤ} (U V W : WeightedVariation B.M w) (x : B.X)
local notation "G" => WeightedVariation.V (U.plus (V.plus W))
local notation "D" => ordered U.r V.r W.r

/-- Retain the first two blocks, the two outer blocks, or the
last two blocks, in that order. -/
def cuts : Fin 3 → Submodule ℂ (Mat (U.r + (V.r + W.r))) :=
  ![constraint U V W x D, constraint U W V x (D).swap, constraint V W U x (D).rotate]

theorem bounded_cuts {N : ℕ}
    (h₁ : lieDenominator (B := B) (U.plus V).V (point x) ≤ N)
    (h₂ : lieDenominator (B := B) (U.plus W).V (point x) ≤ N)
    (h₃ : lieDenominator (B := B) (V.plus W).V (point x) ≤ N) :
    ∀ i, BoundedLie (G).weight (G).label ((G).Q x) ((G).H x x) (cuts U V W x i) N := by
  have hq : q (G) x = (D).put (q U.V x) (q V.V x) (q W.V x) :=
    (q_plus U (V.plus W) x).trans (congrArg (block (q U.V x)) (q_plus V W x))
  have hg : GradingLie.fiber (G) x =
      (D).put (GradingLie.fiber U.V x) (GradingLie.fiber V.V x) (GradingLie.fiber W.V x) :=
    (grade_plus U (V.plus W) x).trans (congrArg (block (GradingLie.fiber U.V x)) (grade_plus V W x))
  intro i
  fin_cases i
  · exact bounded_lift U V W x D (G) hq hg h₁
  · exact bounded_lift U W V x (D).swap (G) hq hg h₂
  · exact bounded_lift V W U x (D).rotate (G) hq hg h₃

theorem intersection_le :
    (⨅ i, cuts U V W x i) ≤ (G).pointLieSpace x ⊔ parabolicSpace (G).label ((G).H x x) := by
  intro M hM
  have h := (Submodule.mem_iInf _).mp hM
  have h₁ := (D).parts _ (show M ∈ constraint U V W x D from h 0)
  have h₂ := (D).swap.parts _ (show M ∈ constraint U W V x (D).swap from h 1)
  have h₃ := (D).rotate.parts _ (show M ∈ constraint V W U x (D).rotate from h 2)
  rw [h₁.1]
  exact PairGain.triple_mod_parabolic U V W x h₁.2 h₂.2 h₃.2

end
end ZilberPink.Coordinates.TripleCut
