import ZilberPink.ComparisonOrbitMarkings
import ZilberPink.IsogenyHeightGrading
import ZilberPink.ComparisonCostConclusion

/-!
# Hodge bases with an explicit isogeny budget
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates Tensor
noncomputable section

private theorem grade_span_bound (r m k p : ℕ) :
    ∃ N : ℕ, ∀ {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r} (h : Polarized 1 a Q B)
      {I : Type} {T : I → Matrix (Fin r) (Fin r) ℤ}, GradeSpan h T →
      ∀ {b : ℕ}, 2 ≤ b → (∀ i s t, ‖(T i s t : ℂ)‖ ≤ (b:ℝ)^p) → HodgeBasisBound 1 a B m k (b^N) := by
  obtain ⟨C,d,hC,h⟩ := uniform_basisHeight_of_grade_span r m k
  obtain ⟨N,hN⟩ := CM.absorb_constant C ((p+1)*d)
  refine ⟨N,fun {a Q B} hB {I T} hs {b} hb ht => ?_⟩
  have hu : 1 + (b:ℝ)^p ≤ (b:ℝ)^(p+1) := by
    exact_mod_cast CM.absorb_one hb (le_rfl : b^p ≤ b^p)
  have hh : basisHeight 1 a B m k ≤ b^N := by
    apply hN hb
    rw [pow_mul]
    exact (h hB T hs _ (by positivity) ht).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu _) hC.le)
  have hv := basisHeight_spec 1 a B m k
  exact ⟨hv.1.trans hh,fun j hj p => (hv.2 j hj p).mono hh⟩

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}

theorem bases_of_control (r : ℕ) :
    ∃ N : ℕ → ℕ → ℕ, ∀ {V : Variation M r}, V.weight = 1 →
      ∀ {I : Type} [Finite I] {u : I → ℂ} {Q : Matrix (Fin r) (Fin r) ℚ} {x : X} {b : ℕ},
        MarkedBlocks V Q x u → 2 ≤ b → Control u b → V.MarkedBasisBound Q x (fun m k => b^N m k) := by
  choose N hN using fun m k => grade_span_bound r m k (4*((r*r+1)*2))
  refine ⟨N,?_⟩
  rintro V hw I _ u Q x b ⟨f,hf,hi,hA,P,hP⟩ hb hu
  obtain ⟨e,he,hq,hB,D,T,hs,hT⟩ := marked_generators P hP hA hb hu
  refine ⟨e*f,RationalChange.integral_comp he hf,?_,?_⟩
  · intro v w
    rw [RationalChange.mul_l,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hq,hi]
  rw [hw,RationalChange.mul_l,mul_assoc]
  exact ⟨hB,fun m k => hN m k hB hs hb hT⟩

variable [IrreducibleSpace X]

theorem height_of_bases (V : Variation M r) (Q : Matrix (Fin r) (Fin r) ℚ) (N : ℕ → ℕ → ℕ) :
    ∃ k : ℕ, ∀ {Z : Subvariety X} {x : X}, x ∈ (Z : Set X) → V.dimPointLie x = V.data.g Z →
      ∀ {b : ℕ}, 2 ≤ b → V.MarkedBasisBound Q x (fun m t => b^N m t) → V.intrinsicHeight Z ≤ b^k := by
  obtain ⟨d,_,hd⟩ := lengthBound_of_pointBasisHeight V.weight V.label Q
  let t := basisFormats r (MatrixWords.characterDegree V.weight V.label)
  refine ⟨d+N t.1 t.2,?_⟩
  rintro Z x hx hg b hb ⟨e,he,hq,_,hh⟩
  let B := e.l * V.H x x
  have hi : V.intrinsicHeight Z ≤ d*pointBasisHeight V.weight V.label B := V.intrinsicHeight_le _
    ⟨x,hx,hg,(lengthBound_transport_iff e he hq _).mp (hd B)⟩
  have hk : pointBasisHeight V.weight V.label B ≤ b^N t.1 t.2 := basisHeight_le _ _ _ _ _ (hh t.1 t.2)
  rw [pow_add]
  exact hi.trans (Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hb d)) hk)

end
end ZilberPink.Legendre.IsogenyHeight
