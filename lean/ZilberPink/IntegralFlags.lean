import ZilberPink.FlagMatch
import ZilberPink.MarkedImage
import ZilberPink.WeilTransport

/-!
# Local finiteness of integral identifications of polarized flags

Frames need only display the filtration. No regularity of a
chosen splitting is assumed. Near a pair of polarized flags,
only changes of marking identifying the central pair can identify
flags in the two neighborhoods. This finite set can include
nonidentity elements, even at a single flag.
-/

namespace ZilberPink.Coordinates

open Set Matrix Filter SplitAnalytic
open scoped Topology ComplexOrder

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q R : Matrix (Fin r) (Fin r) ℚ} {B D : Mat r}

/-- Invertible filtration frames admitting a polarized Hodge splitting. -/
def polarizedFrames (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) : Set (Mat r) :=
  {B | B.det ≠ 0 ∧ ∃ H, Polarized w a Q H ∧ ∀ p, step a B p = step a H p}

theorem Polarized.mem_polarizedFrames (hB : Polarized w a Q B) : B ∈ polarizedFrames w a Q :=
  ⟨hB.basis, B, hB, fun _ => rfl⟩

private theorem exists_continuous_projector (hB : B ∈ polarizedFrames w a Q) (p : ℤ) :
    ∃ P : Mat r → Mat r, ContinuousAt P B ∧ ∀ᶠ D in 𝓝 B, ∀ H, Polarized w a Q H →
      (∀ q, step a D q = step a H q) → P D = projector a H p := by
  obtain ⟨hb, H₀, h₀, he₀⟩ := hB
  let A := fun D : Mat r => adapted a p H₀ (D * B⁻¹)
  have he : A B = H₀ := by
    unfold A
    rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hb), adapted_one]
  have ha : Continuous A := by
    apply continuous_matrix
    intro i j
    by_cases h : p ≤ a j
    · simp only [A, adapted, if_pos h]
      fun_prop
    · simp only [A, adapted, if_neg h]
      fun_prop
  have hn : (A B).det ≠ 0 := he.symm ▸ h₀.basis
  have hi : ContinuousAt Inv.inv (A B) := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hn
  refine ⟨fun D => op a (A D) (above p),
    (ha.continuousAt.mul continuousAt_const).mul (hi.comp ha.continuousAt), ?_⟩
  filter_upwards [ha.matrix_det.continuousAt.eventually_ne hn] with D hd H hH he
  have hc : projector a H p * A D = A D * diagonal (fun j => above p (a j)) :=
    adapted_columns a p H₀ H B D h₀ hH hb he₀ he
  rw [op, ← hc, mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), mul_one]

/-- The Hermitian form of any polarized splitting is locally a continuous
function of the filtration frame alone. -/
theorem exists_continuous_weilForm (hB : B ∈ polarizedFrames w a Q) :
    ∃ F : Mat r → Mat r, ContinuousAt F B ∧ (F B).PosDef ∧ ∀ᶠ D in 𝓝 B,
      ∀ H, Polarized w a Q H → (∀ p, step a D p = step a H p) → F D = weilForm w a Q H := by
  choose P hc he using exists_continuous_projector hB
  let s := fun p : ℤ => Complex.I ^ p * (star Complex.I) ^ (w - p)
  let T : Mat r → Mat r := fun D i j => ∑ p ∈ Finset.univ.image a, s p * (P p D i j - P (p + 1) D i j)
  have ht : ContinuousAt T B := by
    refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
    have h (p) : ContinuousAt (fun D => P p D i j) B := continuousAt_pi.mp (continuousAt_pi.mp (hc p) i) j
    exact tendsto_finsetSum _ fun p _ => continuousAt_const.mul ((h p).sub (h (p + 1)))
  let F := fun D => (Q.map (algebraMap ℚ ℂ)).transpose * T D
  have hF : ∀ᶠ D in 𝓝 B, ∀ H, Polarized w a Q H →
      (∀ p, step a D p = step a H p) → F D = weilForm w a Q H := by
    filter_upwards [(eventually_all_finset (Finset.univ.image a)).mpr
      (fun p _ => (he p).and (he (p + 1)))] with D hd H hH heq
    have ho : T D = torusOperator w a H Complex.I := by
      ext i j
      change _ = op a H s i j
      rw [op_eq_sum]
      exact Finset.sum_congr rfl fun p hp => by rw [(hd p hp).1 H hH heq, (hd p hp).2 H hH heq]
    exact congrArg (fun A => (Q.map (algebraMap ℚ ℂ)).transpose * A) ho
  obtain ⟨_, H₀, h₀, he₀⟩ := hB
  refine ⟨F, continuousAt_const.mul ht, ?_, hF⟩
  rw [hF.self_of_nhds H₀ h₀ he₀]
  exact weil_posDef h₀

/-- One finite set contains all integral isometries between the polarized
flags represented near these two frames. -/
theorem finite_integralFlagTransports_near (hB : B ∈ polarizedFrames w a Q) (hD : D ∈ polarizedFrames w a R) :
    ∃ K : Finset (RationalChange r), ∀ᶠ t in 𝓝 (B, D), t.1 ∈ polarizedFrames w a Q →
      t.2 ∈ polarizedFrames w a R → integralFlagTransports a Q R t.1 t.2 ⊆ ↑K := by
  obtain ⟨F, hf, _, hf'⟩ := exists_continuous_weilForm hB
  obtain ⟨H, hh, hp, hh'⟩ := exists_continuous_weilForm hD
  obtain ⟨K, hK⟩ := finite_integral_isometries_near (x := (B, D))
    (hf.comp continuousAt_fst) (hh.comp continuousAt_snd) hp
  refine ⟨K, ?_⟩
  filter_upwards [hK, (continuous_fst.tendsto (B, D)).eventually hf',
    (continuous_snd.tendsto (B, D)).eventually hh'] with t hk hf hh ht ht' e he
  obtain ⟨_, L, hL, heL⟩ := ht
  obtain ⟨_, N, hN, heN⟩ := ht'
  refine hk e he.1 fun v => ?_
  simp only [Function.comp_apply, hf L hL heL, hh N hN heN]
  exact quadratic_weilForm_transport hL hN ⟨he.1, he.2.1, fun p => by rw [← heL, ← heN, he.2.2]⟩ v

theorem finite_integralFlagTransports (hB : B ∈ polarizedFrames w a Q) (hD : D ∈ polarizedFrames w a R) :
    (integralFlagTransports a Q R B D).Finite := by
  obtain ⟨K, hK⟩ := finite_integralFlagTransports_near hB hD
  exact K.finite_toSet.subset (hK.self_of_nhds hB hD)

theorem finite_integralFlagStabilizer (hB : B ∈ polarizedFrames w a Q) :
    (integralFlagTransports a Q Q B B).Finite :=
  finite_integralFlagTransports hB hB

private theorem flagMatch_transport (hb : B.det ≠ 0) (hd : D.det ≠ 0) (e : RationalChange r) :
    flagMatch a (e.l * B) D = 0 ↔ ∀ p, e.l.mulVec '' step a B p = step a D p := by
  have h : (e.l * B).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero e.det_left_ne_zero hb
  rw [flagMatch_eq_zero a h hd]
  simp only [step, columnSpace_mul]

/-- In sufficiently small neighborhoods, every identification of nearby
polarized flags identifies the two central flags. -/
theorem eventually_integralFlagTransports_subset (hB : B ∈ polarizedFrames w a Q)
    (hD : D ∈ polarizedFrames w a R) :
    ∀ᶠ t in 𝓝 (B, D), t.1 ∈ polarizedFrames w a Q → t.2 ∈ polarizedFrames w a R →
      integralFlagTransports a Q R t.1 t.2 ⊆ integralFlagTransports a Q R B D := by
  obtain ⟨K, hK⟩ := finite_integralFlagTransports_near hB hD
  have he (e : RationalChange r) :
      ∀ᶠ t in 𝓝 (B, D), flagMatch a (e.l * t.1) t.2 = 0 → flagMatch a (e.l * B) D = 0 := by
    by_cases h : flagMatch a (e.l * B) D = 0
    · exact Eventually.of_forall fun _ _ => h
    have hc : Continuous (fun t : Mat r × Mat r => flagMatch a (e.l * t.1) t.2) := by
      refine continuous_pi fun ij => ?_
      unfold flagMatch
      split_ifs <;> fun_prop
    exact (hc.continuousAt.eventually_ne (x := (B, D)) h).mono fun _ hn hz => (hn hz).elim
  filter_upwards [hK, (eventually_all_finset K).mpr (fun e _ => he e)] with t hk he hb hd e he'
  refine ⟨he'.1, he'.2.1, (flagMatch_transport hB.1 hD.1 e).mp ?_⟩
  exact he e (hk hb hd he') ((flagMatch_transport hb.1 hd.1 e).mpr he'.2.2)

end ZilberPink.Coordinates
