import ZilberPink.RationalAdvanceEstimate
import ZilberPink.PointMotionEscape
import ZilberPink.PointSectorExceptional

/-!
# Exact Lie projector denominators for height witnesses

A witness at an arithmetic point may be any subvariety with no
greater orbit rank than the optimum. It need not have bounded
chart cost or be defined over the algebraic numbers.
-/

namespace ZilberPink.Coordinates.RationalAdvance

open Matrix Set Function Filter GradingProjector
open scoped Topology
noncomputable section

open Precision
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

def DenominatorWitnesses (A : Set B.X) : Prop :=
  ∃ H : ℕ → ℕ, Subpower atTop H id ∧ ∀ᶠ k : ℕ in atTop,
    ∀ Y ∈ optima V.data.e (B.M.arithmeticInside A), B.M.chartCost Y ≤ k →
      ∀ x ∈ (Y : Set B.X), B.M.pointsOf (fun _ => x) 0 ∈ B.M.chartBounded k →
        ∃ W : Subvariety B.X, x ∈ (W : Set B.X) ∧ V.data.a W ≤ V.data.a Y ∧ lieDenominator V W ≤ 2^H k

theorem log_growth {H : ℕ → ℕ} (hH : Subpower atTop H id) (N : ℕ) :
    Subpower atTop (fun k => (Nat.log 2 k + 3 + H k)*N) id := by
  have h : Subpower atTop (fun k => Nat.log 2 k) id := by
    intro i
    filter_upwards [subpower_bandBits tendsto_id i] with k hk
    exact (Nat.pow_le_pow_left (show Nat.log 2 k ≤ bandBits k by unfold bandBits; omega) i).trans hk
  exact ((h.add tendsto_id (subpower_const tendsto_id _)).add tendsto_id hH).mul (subpower_const tendsto_id _)

theorem more_bits {c y H k : ℕ} (hc : c ≤ k) (hy : y ≤ 2^H) (N : ℕ) :
    (2+c+y)^N ≤ 2^((Nat.log 2 k+3+H)*N) := by
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  let t := 2^(Nat.log 2 k + 1 + H)
  have hp : 1 ≤ t := one_le_pow₀ (by decide)
  have ha : k ≤ t := (Nat.lt_pow_succ_log_self one_lt_two k).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hb : 2^H ≤ t := Nat.pow_le_pow_right (by decide) (by omega)
  have he : 2^(Nat.log 2 k+3+H) = t*4 := by
    rw [show Nat.log 2 k+3+H = (Nat.log 2 k+1+H)+2 by omega,pow_add]; rfl
  rw [he]
  omega

theorem witnesses_iff (hM : B.M.StableOverAlgebraics) (A : Set B.X) :
    DenominatorWitnesses V A ↔ V.HasPointHeightWitnesses A := by
  let W := fun f : Subvariety B.X → ℕ =>
    ∃ H : ℕ → ℕ, Subpower atTop H id ∧ ∀ᶠ k : ℕ in atTop,
      ∀ Y ∈ optima V.data.e (B.M.arithmeticInside A), B.M.chartCost Y ≤ k →
        ∀ x ∈ (Y : Set B.X), B.M.pointsOf (fun _ => x) 0 ∈ B.M.chartBounded k →
          ∃ Z : Subvariety B.X, x ∈ (Z : Set B.X) ∧ V.data.a Z ≤ V.data.a Y ∧ f Z ≤ 2^H k
  have h (f g : Subvariety B.X → ℕ) (he : ∃ N : ℕ, ∀ (Z Y : Subvariety B.X),
      Z ≤ Y → Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) →
      g Y ≤ (2+B.M.chartCost Z+f Y)^N) (hf : W f) : W g := by
    obtain ⟨N,hN⟩ := he
    obtain ⟨H,hH,hh⟩ := hf
    refine ⟨_,log_growth hH N,?_⟩
    filter_upwards [hh] with k hk Y hY ha x hx hp
    obtain ⟨Z,hz,hd,hb⟩ := hk Y hY ha x hx hp
    let X := B.M.pointsOf (fun _ => x) 0
    have he := hM.defined_of_chartBounded hp
    have hcost := (B.M.chartCost_le_iff he _).mpr hp
    exact ⟨Z,hz,hd,(hN X Z (singleton_subset_iff.mpr hz) he).trans (more_bits hcost hb N)⟩
  exact ⟨h _ _ (height_of_site V hM),h _ _ (denominator_of_site V hM)⟩

theorem finite_descent (hM : B.M.StableOverAlgebraics) {A : Set B.X}
    (hA : Chow.DefinedOverAlgebraics B.M.chow A)
    (hw : DenominatorWitnesses V (A ∩ {x | V.pointOrbitRank x + 2 ≤ V.data.a (whole B.X)}))
    (hj : V.HasDropJetPatches A) (he : B.MotionEscapeTest V A) :
    (optima V.data.e (inside A)).Finite ∧
      ∀ Y ∈ optima V.data.e (inside A), Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X) :=
  B.finite_descent_of_displaced_jets hM hA hj
    (.of_orbit_drop hM hA ((witnesses_iff V hM _).mp hw)) he


end
end ZilberPink.Coordinates.RationalAdvance
