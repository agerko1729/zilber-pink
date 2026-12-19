import ZilberPink.CMHeightGrade
import ZilberPink.CMHeightValues
import ZilberPink.LiftPairIntegral

/-!
# Joint arithmetic height from scaled Hodge gradings

The marked estimate is valid at any point of maximal point-group
dimension. The same estimate for singletons is closed under direct
sums, by multiplying the budgets in the two integral markings.
-/

namespace ZilberPink.Legendre.CM

open Coordinates
noncomputable section
open Tensor HodgeSum

variable {X : Type} [TopologicalSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {W : Variation M s}
    {Q : Matrix (Fin r) (Fin r) ℚ} {R : Matrix (Fin s) (Fin s) ℚ} {x : X} {H K : ℕ}

def MarkedGradeCost (V : Variation M r) (Q : Matrix (Fin r) (Fin r) ℚ) (x : X) (H : ℕ) : Prop :=
  ∃ e : RationalChange r, e.integral ∧
    (∀ u v, pairing Q (e.l.mulVec u) (e.l.mulVec v) = pairing (V.Q x) u v) ∧
    Polarized V.weight V.label Q (e.l * V.H x x) ∧ GradeCost (grade V.weight V.label (e.l * V.H x x)) H

theorem MarkedGradeCost.mono (h : MarkedGradeCost V Q x H) (hK : H ≤ K) : MarkedGradeCost V Q x K := by
  obtain ⟨e,he,hq,hB,h⟩ := h
  exact ⟨e,he,hq,hB,h.mono hK⟩

theorem MarkedGradeCost.directSum (h : MarkedGradeCost V Q x H) (g : MarkedGradeCost W R x K)
    (hw : V.weight = W.weight) : MarkedGradeCost (V.directSum W hw) (block Q R) x (H*K) := by
  obtain ⟨e,he,hq,hA,h⟩ := h
  obtain ⟨f,hf,hr,hB,g⟩ := g
  refine ⟨e.blockChange f,RationalChange.blockChange_integral he hf,?_,?_⟩
  · intro u v
    change pairing _ ((block e.l f.l).mulVec u) ((block e.l f.l).mulVec v) = pairing (block _ _) u v
    rw [pairing_block,pairing_block,left_mulVec,left_mulVec,right_mulVec,right_mulVec,hq,hr]
  let T := block e.l f.l * block (V.H x x) (W.H x x)
  change Polarized V.weight (Fin.append V.label W.label) _ T ∧
    GradeCost (grade V.weight (Fin.append V.label W.label) T) _
  unfold T
  rw [block_mul,grade_block _ _ _ hA.basis hB.basis]
  rw [← hw] at hB g
  exact ⟨hA.block hB,h.block g⟩

def HasGradeBound (V : Variation M r) (S : Set X) : Prop :=
  ∃ (Q : Matrix (Fin r) (Fin r) ℚ) (N : ℕ), ∀ x ∈ S, Chow.DefinedOverAlgebraics M.chow {x} →
    MarkedGradeCost V Q x (pointBudget M x ^ N)

theorem HasGradeBound.directSum {S T : Set X} (h : HasGradeBound V S) (g : HasGradeBound W T)
    (hw : V.weight = W.weight) : HasGradeBound (V.directSum W hw) (S ∩ T) := by
  obtain ⟨Q,i,hi⟩ := h
  obtain ⟨R,j,hj⟩ := g
  refine ⟨block Q R,i+j,fun x hx hd => ?_⟩
  rw [pow_add]
  exact (hi x hx.1 hd).directSum (hj x hx.2 hd) hw

variable [IrreducibleSpace X]

theorem intrinsicHeight_of_grade (V : Variation M r) (Q : Matrix (Fin r) (Fin r) ℚ) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ {Z : Subvariety X} {x : X}, x ∈ (Z : Set X) →
      V.dimPointLie x = V.data.g Z → ∀ {H}, MarkedGradeCost V Q x H →
        (V.intrinsicHeight Z:ℝ) ≤ C*(1+(H:ℝ)^2)^N := by
  let t := basisFormats r (MatrixWords.characterDegree V.weight V.label)
  obtain ⟨d,hd,h⟩ := lengthBound_of_pointBasisHeight V.weight V.label Q
  obtain ⟨C,N,hC,hb⟩ := uniform_basisHeight_of_grade_span r t.1 t.2
  refine ⟨(d:ℝ)*C,N,by positivity,?_⟩
  rintro Z x hx hm H ⟨e,he,hp,hB,hg⟩
  obtain ⟨I,T,hs,hT⟩ := hg.generators hB
  let b := pointBasisHeight V.weight V.label (e.l * V.H x x)
  have hh : V.intrinsicHeight Z ≤ d*b := V.intrinsicHeight_le Z
    ⟨x,hx,hm,(lengthBound_transport_iff e he hp _).mp (h (e.l * V.H x x))⟩
  have h' : (b:ℝ) ≤ C*(1+(H:ℝ)^2)^N := hb hB T hs _ (sq_nonneg _) hT
  rw [mul_assoc]
  exact (Nat.cast_le.mpr hh).trans (by rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _))

theorem HasGradeBound.point_height {S : Set X} (h : HasGradeBound V S) : V.ArithmeticPointHeightBound S := by
  obtain ⟨Q,k,hk⟩ := h
  obtain ⟨C,d,hC,h⟩ := intrinsicHeight_of_grade V Q
  obtain ⟨N,hN⟩ := absorb_constant C ((k*2+1)*d)
  refine ⟨N,fun x hx he => hN (two_le_pointBudget M x) ?_⟩
  let b := pointBudget M x
  have hh : 1+(b^k)^2 ≤ b^(k*2+1) := absorb_one (two_le_pointBudget M x) (pow_mul b k 2).symm.le
  have hm : 1+(↑(b^k):ℝ)^2 ≤ (b:ℝ)^(k*2+1) := by exact_mod_cast hh
  rw [pow_mul]
  exact (h (Set.mem_singleton x) (maximal_at_singleton V x) (hk x hx he)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm _) hC.le)

end
end ZilberPink.Legendre.CM
