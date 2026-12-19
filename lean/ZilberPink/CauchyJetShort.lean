import ZilberPink.CauchyJetDecay
import ZilberPink.CauchyJetLift
import ZilberPink.FrameTaylorTransport

namespace ZilberPink.ArithmeticFrame

open Set Function Filter
open scoped Topology
noncomputable section


open RiemannCover CauchyJet
open scoped Matrix.Norms.L2Operator
namespace Frame
variable {P : Finset ℂ} {n : ℕ} {M : Model P n} {G : Type} [Group G] [Finite G]
    {D : Deck M G} {h : M.IsArithmetic} (A : Frame D h)
    {I : Type} [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)

private theorem patch (T : Energy.PlaneChart M.S.A.proj) {p q : ℂ} {r C : ℝ} {K : Set ℂ}
    (hr : 0 < r) (hpq : ‖p-q‖ ≤ r/4) (hT : Metric.closedBall q r ⊆ T.domain ∩ K)
    (hC : ∀ x : M.Ω, (M.π x).val ∈ K → ‖permute ℂ ρ (A.value x)‖ ≤ C ∧ ‖permute ℂ ρ (A.inverse x)‖ ≤ C) :
    Patch p q (A.localMatrix ρ T p false) (A.localMatrix ρ T q true) r C := by
  have hp (t : ℂ) (ht : ‖t‖ ≤ r/2) : p+t ∈ T.domain ∩ K := by
    apply hT
    rw [Metric.mem_closedBall,dist_eq_norm,show p+t-q = p-q+t by ring]
    linarith [norm_add_le (p-q) t]
  have hq (t : ℂ) (ht : ‖t‖ ≤ r) : q+t ∈ T.domain ∩ K := by
    apply hT
    simpa [Metric.mem_closedBall,dist_eq_norm] using ht
  have hc (z) (hz : z ∈ T.domain ∩ K) : (M.π (T.lift z)).val ∈ K :=
    (show (M.π (T.lift z)).val = z from T.proj z hz.1).symm ▸ hz.2
  exact ⟨hr,hpq,fun t ht => A.localMatrix_analytic ρ T p false t (hp t ht).1,
    fun t ht => A.localMatrix_analytic ρ T q true t (hq t ht).1,
    fun t ht => (hC _ (hc _ (hp t ht))).2,fun t ht => (hC _ (hc _ (hq t ht))).1,
    .of_forall (A.localMatrix_inverse ρ T p q)⟩

variable [ConnectedSpace M.Ω]

/-- With the two lifts in one flat chart, parallel transport identifies
their coordinates. The same error prefactor works for every permutation
register. Choose m solely from R using CauchyJet.exists_length. -/
theorem short_transport {K : Set ℂ} (hK : IsCompact K) (hP : K ⊆ PathCover.punctured P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ), 1 ≤ R → ∀ (m : ℕ), (2*R)^4*(1/2:ℝ)^m ≤ 1/2 →
      ∀ (I : Type) [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)
        (T : Energy.PlaneChart M.S.A.proj) (x y : M.Ω), x ∈ T.region → y ∈ T.region →
      ∀ r : ℝ, 0 < r → 2*r ≤ R → (r/4)⁻¹ ≤ R → ‖(M.π x).val-(M.π y).val‖ ≤ r/4 →
        Metric.closedBall (M.π y).val r ⊆ T.domain ∩ K →
      ∀ d, ‖A.cauchyTransport ρ x y d (m*d) - 1‖ ≤ C*(1/2:ℝ)^d := by
  obtain ⟨B,hB⟩ := A.bounded_registers hK hP
  refine ⟨2*B^2,by positivity,fun R hR m hm I _ _ ρ T x y hx hy r hr h₁ h₂ hp hq d => ?_⟩
  have H := A.patch ρ T hr hp hq (hB I ρ)
  have he (z : M.Ω) (hz : z ∈ T.region) (b : Bool) :
      jets (A.localMatrix ρ T (M.π z).val b) = A.jet ρ z b :=
    funext fun k => funext fun i => funext fun j => A.localMatrix_coeff ρ T z hz b i j k
  unfold cauchyTransport
  rw [← he x hx,← he y hy]
  exact H.decay hR h₁ h₂ hm d

end Frame
end
end ZilberPink.ArithmeticFrame
