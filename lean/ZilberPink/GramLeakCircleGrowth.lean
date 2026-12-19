import ZilberPink.GramLeakCircle
import ZilberPink.GramLeakDisks
import ZilberPink.GramLeakCircleFactors

namespace ZilberPink.GramLeak

open Set Function Filter
open scoped Topology
noncomputable section

open Metric FrameTaylor CauchyJet RiemannCover CauchyGate Matrix
open scoped Matrix.Norms.L2Operator
variable {P : Finset ℂ} {K : Set ℂ}

/-- The meromorphic extension estimate allows the two centers to
move independently over compact sets. Only their mutual separation
and an upper bound on the two radii enter the exponential rate. -/
theorem circle_growth {ε b : ℝ} (hε : 0 < ε) (hK : IsCompact K) (hP : K ⊆ PathCover.punctured P) :
    ∃ R : ℝ, 1 ≤ R ∧
      ∀ (n : ℕ) (M : Model P n) [ConnectedSpace M.Ω] (G : Type) [Group G] [Finite G]
        (D : ArithmeticFrame.Deck M G) (h : M.IsArithmetic) (A : ArithmeticFrame.Frame D h),
      ∃ B : ℝ, 1 ≤ B ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)
        (x y : M.Ω), (M.π x).val ∈ K → (M.π y).val ∈ K → ε ≤ ‖(M.π y).val-(M.π x).val‖ →
        ∀ s t : ℂ, ‖s‖ ≤ b → ‖t‖ ≤ b → ∀ d l, ‖circle A ρ x y d l s t‖ ≤ B*R^(6*d+7*l) := by
  obtain ⟨r,hr,hε',H⟩ := matrix_disks hK hP hε
  let R := max 1 (max b (max r⁻¹ (diam K+r)))
  have hR : 1 ≤ R := le_max_left ..
  have hb : b ≤ R := (le_max_left ..).trans (le_max_right ..)
  have hi : r⁻¹ ≤ R := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  refine ⟨2*R,by linarith,fun n M _ G _ _ D h A => ?_⟩
  obtain ⟨B,hB,hA⟩ := H n M G D h A
  refine ⟨B^2,one_le_pow₀ hB,fun I _ _ ρ x y hx hy hdist s t hs ht d l => ?_⟩
  let p := (M.π x).val
  let q := (M.π y).val
  have hd : ‖q-p‖+r ≤ R := by
    rw [← dist_eq_norm]
    exact (add_le_add_left (dist_le_diam_of_mem hK.isBounded hy hx) r).trans
      ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))
  have hu : r ≤ R := by linarith [norm_nonneg (q-p)]
  let W := 2*R
  have hw : 0 ≤ W := by unfold W;positivity
  have hseries (z : M.Ω) (hz : (M.π z).val ∈ K) (u : Bool) (k : ℕ) :
      ‖series (A.jet ρ z u) k‖ ≤ B*W^(2*k) := by
    obtain ⟨F,hF,he⟩ := hA I ρ z hz u
    rw [← he]
    exact series_norm hF hr hR hi hu k
  have h₁ := hseries x hx false d
  have h₂ := hseries y hy true l
  have h₃ : ‖shift I p q d l‖ ≤ W^(l+d) := shift_norm hr hR hi hd d l
  have h₄ : ‖mult I (fun z => (q-p+z)⁻¹^d) l‖ ≤ W^(d+2*l) := inverse_mult_norm hr hR hi hu (hε'.trans hdist) d l
  have h₅ : ‖principal I s d‖ ≤ W^(2*d) := scale_norm hR (hs.trans hb) _ fun j => Nat.sub_le _ _
  have h₆ : ‖taylor I t l‖ ≤ W^(2*l) := scale_norm hR (ht.trans hb) _ fun j => j.isLt.le
  have ha : ‖raw A ρ x y d l‖ ≤ (B*W^(2*l)*W^(l+d))*(B*W^(2*d)) :=
    (l2_opNorm_mul _ _).trans (mul_le_mul
      ((l2_opNorm_mul _ _).trans (mul_le_mul h₂ h₃ (norm_nonneg _) (by positivity))) h₁ (norm_nonneg _) (by positivity))
  have he : ‖extension A ρ x y d l‖ ≤ W^(d+2*l)*((B*W^(2*l)*W^(l+d))*(B*W^(2*d))) :=
    (l2_opNorm_mul _ _).trans (mul_le_mul h₄ ha (norm_nonneg _) (by positivity))
  calc
    _ ≤ W^(2*l)*(W^(d+2*l)*((B*W^(2*l)*W^(l+d))*(B*W^(2*d))))*W^(2*d) :=
      (l2_opNorm_mul _ _).trans (mul_le_mul
        ((l2_opNorm_mul _ _).trans (mul_le_mul h₆ he (norm_nonneg _) (by positivity))) h₅ (norm_nonneg _) (by positivity))
    _ = _ := by
      change _ = B^2*W^(6*d+7*l)
      rw [show 6*d+7*l=(2*l)+(d+2*l)+(2*l)+(l+d)+(2*d)+(2*d) by omega]
      simp only [pow_add]
      ring

end
end ZilberPink.GramLeak
