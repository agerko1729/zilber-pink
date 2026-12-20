import ZilberPink.HeckeDegreeMoving
import ZilberPink.IsogenyHeightPowers

/-!
# Bounding intrinsic height on elliptic subvarieties

In a fixed arithmetic family the chart cost and the least determinants
between frozen non-CM coordinates bound intrinsic height polynomially.
No height or determinant estimate at a moving algebraic specialization
is required.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates Set AffineLine Factors
noncomputable section

variable {X I : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {f : I → X → Space twice}

open CM
variable [IrreducibleSpace X] [Finite I] {W : WeightedVariation M 1} {hM : M.StableOverAlgebraics}

/-- Unmatched pairs have index zero. The first parameter must be non-CM. -/
def FrozenIndices (f : I → X → Space twice) (Y : Subvariety X) (b : ℕ) : Prop :=
  ∀ i j, Frozen f Y i → Frozen f Y j → ∀ x ∈ (Y : Set X), values f x i ∉ exceptional →
    matchIndex (values f x i) (values f x j) ≤ b

theorem Presentation.height_of_frozen (P : Presentation W (values f)) (hs : M.Smooth)
    (h : ArithmeticParameters hM f) :
    ∃ N : ℕ, ∀ {Y : Subvariety X}, Chow.DefinedOverAlgebraics M.chow (Y : Set X) →
      ∀ {b}, 2 + M.chartCost Y ≤ b → FrozenIndices f Y b → W.V.intrinsicHeight Y ≤ b^N := by
  classical
  obtain ⟨s,he⟩ := h.fixed_cost
  obtain ⟨t,ht⟩ := h.moving_index
  obtain ⟨C,_,hc⟩ := discriminant_arithmeticCost
  obtain ⟨d,hd⟩ := absorb_constant C (s*4)
  obtain ⟨k,hk⟩ := P.intrinsicHeight
  let A : Parameters W (values f) := ⟨P.1,fun x => (P.2.choose_spec.2 x).choose⟩
  refine ⟨(d+t+1)*k,fun {Y} hy {b} hb hi => ?_⟩
  obtain ⟨x,hx,hg⟩ := M.exists_arithmetic_generic Y
  have hr : W.V.pointOrbitRank x = W.V.data.a Y := le_antisymm
    ((W.V.domain_isGreatest Y).2 ⟨x,hx,rfl⟩) ((A.domain_le_of_pattern (h.pattern hg)).trans_eq (A.rank x).symm)
  have hb' : 2 ≤ b := by omega
  have hu : b ≤ b^(d+t+1) := Nat.le_self_pow (by omega) _
  rw [pow_mul]
  refine hk hx (W.V.group_of_max_orbit_smooth hs hx hr) (hb'.trans hu) ⟨?_,?_⟩
  · intro i hq
    have hi' : values f x i ≠ 0 ∧ values f x i ≠ 1 := by simpa [twice] using P.1 x i
    have hh : values f x i ∈ exceptional := ⟨hi'.1,hi'.2,hq⟩
    have hp := mem_discIndex hh
    have hf := (he hy hx i (h.frozen_of_algebraic hg (exceptional_algebraic hh))).mono (Nat.pow_le_pow_left hb s)
    have hle : discIndex (values f x i) ≤ b^d := hd hb' (by
      simpa only [Nat.cast_pow,pow_mul] using hc (i:=0) hf hp)
    exact ⟨_,hle.trans (Nat.pow_le_pow_right (by omega) (by omega)),primitivePoints_subset _ hp.2⟩
  intro i j hn hm
  apply (matchIndex_le_iff (P.1 x i) (P.1 x j) (PlaneGraph.mem_pick (P.1 x i))
    (PlaneGraph.mem_pick (P.1 x j)) hm _).mp
  by_cases hc : Frozen f Y i ∧ Frozen f Y j
  · exact (hi i j hc.1 hc.2 x hx (fun e => hn e.2.2)).trans hu
  exact ((ht hy hx hg i j hc).trans (Nat.pow_le_pow_left hb t)).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem Presentation.optimalHeightBound_of_frozen (P : Presentation W (values f)) (hs : M.Smooth)
    (h : ArithmeticParameters hM f) {S : Set X} {k : ℕ}
    (hf : ∀ Y ∈ optima W.V.data.e (M.arithmeticInside S), FrozenIndices f Y ((2+M.chartCost Y)^k)) :
    W.V.OptimalHeightBound S := by
  obtain ⟨d,hd⟩ := P.height_of_frozen hs h
  refine ⟨(k+1)*d,fun Y hy => ?_⟩
  rw [pow_mul]
  refine hd hy.1.2 (Nat.le_self_pow (by omega) _) (fun i j hi hj x hx hn => ?_)
  exact (hf Y hy i j hi hj x hx hn).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))

theorem Presentation.height_of_determinants (P : Presentation W (values f)) (hs : M.Smooth)
    (h : ArithmeticParameters hM f) (hb : DeterminantBound) :
    ∃ N : ℕ, ∀ {Y : Subvariety X}, Chow.DefinedOverAlgebraics M.chow (Y : Set X) →
      W.V.intrinsicHeight Y ≤ (2 + M.chartCost Y)^N := by
  obtain ⟨k,hk⟩ := determinantBound_iff_matchIndex.mp hb
  obtain ⟨s,hs'⟩ := h.fixed_cost
  obtain ⟨d,hd⟩ := P.height_of_frozen hs h
  refine ⟨((s+1)*(k+1))*d,fun {Y} hY => ?_⟩
  let b := 2+M.chartCost Y
  rw [pow_mul]
  refine hd hY (Nat.le_self_pow (by positivity) _) (fun i j hi hj x hx hn => ?_)
  have h₂ : 2 ≤ b := by unfold b; omega
  have h₃ : 2 ≤ b^(s+1) := h₂.trans (Nat.le_self_pow (by omega) _)
  have ht (i) (hi : Frozen f Y i) : Cost (values f x i) (b^(s+1)) :=
    (hs' hY hx i hi).mono (Nat.pow_le_pow_right (by omega) (Nat.le_succ s))
  rw [pow_mul]
  exact (hk h₃ (P.1 x i) (P.1 x j) (ht i hi) (ht j hj) hn).trans
    (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))

end
end ZilberPink.Legendre.IsogenyHeight
