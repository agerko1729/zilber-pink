import ZilberPink.RiemannCoverDual
import ZilberPink.RiemannCoverSelector

namespace ZilberPink.RiemannCover

open Function Set Filter MeasureTheory Energy
open scoped Topology ContDiff
noncomputable section

variable {Ω : Type} [TopologicalSpace Ω] {A : PlaneAtlas Ω} {f g : Ω → ℂ}

variable [MeasurableSpace Ω] [BorelSpace Ω] [T2Space Ω]

structure Distribution (A : PlaneAtlas Ω) where
  val : (Ω → ℂ) →ₗ[ℂ] ℂ
  constant : ℝ
  nonneg : 0 ≤ constant
  zero : ∀ f ∈ tests A, val (W A plus f) = 0
  bound : ∀ {f : Ω → ℂ}, f ∈ tests A → ∀ {K : Set Ω}, IsCompact K → support f ⊆ K →
    ∀ {M R : ℝ}, 0 ≤ M → 1 ≤ R → (∀ x ∈ K, ‖f x‖ ≤ M) → (∀ x ∈ K, ‖A.proj x‖ ≤ R) →
      ‖val f‖ ≤ constant * R^2 * (1 + A.area.real K) * M

theorem exists_distribution {x : Ω} {b : Ω → ℂ} (hb : Selector A b x) :
    ∃ T : Distribution A, ∀ {y : Ω}, A.proj y = A.proj x → ∀ {f : Ω → ℂ}, Selector A f y →
      T.val (kernel A f y) = (∫ z, b z * kernel A f y z ∂A.area) + (∫ z, kernel A b x z * f z ∂A.area) := by
  let a := A.proj x
  let β : tests A := ⟨_,hb.kernel⟩
  let B : tests A := ⟨b,hb.test⟩
  let Z := times (coord_field A a)
  obtain ⟨S,hS⟩ := exists_solution β
  let T₀ := pairing B + S.toLinearMap.comp ((weighted A).comp Z)
  obtain ⟨T,hT⟩ := T₀.exists_extend
  have he (k : tests A) : T k.val = pairing B k + S (weighted A (Z k)) := LinearMap.congr_fun hT k
  have ha : Z β = diff A plus B := Subtype.ext hb.away.cancel
  let b' := ‖lp A ⟨star B.val,test_star B.property⟩‖
  refine ⟨⟨T,b' + ‖S‖ * (1+‖a‖),by dsimp [b']; positivity,?_,?_⟩,?_⟩
  · intro f hf
    let k : tests A := ⟨f,hf⟩
    have hz : Z (diff A plus k) = diff A plus (Z k) := by
      apply Subtype.ext
      change coord A a * W A plus f = W A plus (coord A a * f)
      rw [W_mul _ (coord_field A a) hf.1,W_coord,zero_mul,zero_add]
    change T (diff A plus k).val = 0
    rw [he,hz,hS,show pairing β (Z k) = pairing (Z β) k from pairing_times _ _ _,ha,add_comm]
    exact pairing_parts plus B k
  · intro f hf K hk hs M R hm hr hM hR
    let k : tests A := ⟨f,hf⟩
    have hn : 0 ≤ A.area.real K := measureReal_nonneg
    have hu := norm_lp_le k hk hs hm hM
    have hv : ‖weighted A (Z k)‖ ≤ R * ((1+‖a‖)*R*M) * (1 + A.area.real K) := by
      refine weighted_le (Z k) hk (fun _ h => hs (right_ne_zero_of_mul h)) (by positivity) hr ?_ hR
      intro z hz
      change ‖(A.proj z-a)*f z‖ ≤ _
      rw [norm_mul]
      refine mul_le_mul ?_ (hM _ hz) (norm_nonneg _) (by positivity)
      calc
        _ ≤ ‖A.proj z‖ + ‖a‖ := norm_sub_le _ _
        _ ≤ (1+‖a‖)*R := by nlinarith [hR z hz,norm_nonneg a]
    have hu' : ‖lp A k‖ ≤ R^2 * (M * (1 + A.area.real K)) :=
      hu.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hr))
    change ‖T k.val‖ ≤ _
    rw [he]
    calc
      _ ≤ b' * ‖lp A k‖ + ‖S‖ * ‖weighted A (Z k)‖ :=
        (norm_add_le _ _).trans (add_le_add (pairing_le _ _) (S.le_opNorm _))
      _ ≤ b' * (R^2 * (M * (1 + A.area.real K))) + ‖S‖ * (R * ((1+‖a‖)*R*M) * (1 + A.area.real K)) :=
        add_le_add (mul_le_mul_of_nonneg_left hu' (norm_nonneg _)) (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
      _ = _ := by ring
  intro y hy f hf
  let k : tests A := ⟨_,hf.kernel⟩
  let j : tests A := ⟨f,hf.test⟩
  have hx : Z k = diff A plus j := by
    apply Subtype.ext
    change coord A (A.proj x) * kernel A f y = W A plus f
    rw [← hy]
    exact hf.away.cancel
  change T k.val = _
  rw [he,hx,hS,pairing_eq,pairing_eq]

end
end ZilberPink.RiemannCover
