import ZilberPink.AAVBranch
import ZilberPink.AAVImplicit

/-!
# Correcting a transverse analytic equation on the residue locus

The residual must take values locally in the image of the
tangent differential. A section of moderate norm is needed
only for that image. The conclusion includes a displacement
bound in terms of the original residual.
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Filter Coordinates
open scoped Topology

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {x : ℕ → Vec n}
    (N : MaximalSystem L u x) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem exists_gap_zero_of_section {φ : ℕ → Vec n → E} {B : ℕ → E →L[ℂ] Vec n} {D : ℕ → Vec n →L[ℂ] E}
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop) (hm : ∀ i, Moderate L u g (fun a => x a i))
    (hg : Gap L u g x) (hsmall : NegligibleNorm L u g (fun a => φ a (x a)))
    (hφ : ∀ w : ℕ → Vec n, NegligibleNorm L u g (fun a => x a - w a) →
      (∀ᶠ a in (L : Filter ℕ), AnalyticAt ℂ (φ a) (w a)) ∧
        NegligibleNorm L u g (fun a => fderiv ℂ (φ a) (w a) - D a))
    (hD : ModerateNorm L u g D) (hB : ModerateNorm L u g B)
    (hs : ∀ᶠ a in (L : Filter ℕ), (∀ v, B a v ∈ N.tangentSpace a) ∧
      ∀ v ∈ N.tangentSpace a, D a (B a (D a v)) = D a v)
    (hr : ∀ᶠ a in (L : Filter ℕ), ∀ᶠ w in 𝓝 (x a), w ∈ PrimeChart.locus (N.prime a) →
      ∃ v ∈ N.tangentSpace a, D a v = φ a w) :
    ∃ y : ℕ → Vec n, NegligibleNorm L u g (fun a => x a - y a) ∧ Gap L u g y ∧
      ∀ᶠ a in (L : Filter ℕ), φ a (y a) = 0 ∧ ‖x a - y a‖ ≤ 4 * ‖B a (φ a (x a))‖ := by
  have h₀ : ∀ᶠ a in (L : Filter ℕ), N.delta a (x a) = 0 := .of_forall fun _ => sub_self _
  obtain ⟨y,hy,he⟩ := exists_implicit_zero hu hB hD h₀ hsmall (by
    intro w hw
    obtain ⟨ha,hd⟩ := hφ w hw
    exact ⟨ha.mono (fun a ha => ⟨(N.delta_analytic a _).differentiableAt,ha.differentiableAt⟩),
      N.negligible_derivative_delta hu hm hg hw,hd⟩)
  have hT : ∀ᶠ a in (L : Filter ℕ), N.delta a (y a) ∈ N.tangentSpace a := by
    filter_upwards [he,hs] with a he hs
    rw [eq_neg_of_add_eq_zero_left he.1]
    exact (N.tangentSpace a).neg_mem (hs.1 _)
  let f := fun a w => D a (B a (φ a w)) - φ a w
  have hf : ∀ᶠ a in (L : Filter ℕ), ∀ᶠ w in 𝓝 (x a), w ∈ PrimeChart.locus (N.prime a) → f a w = 0 := by
    filter_upwards [hs,hr] with a hs hr
    filter_upwards [hr] with w hw hp
    obtain ⟨v,hv,he⟩ := hw hp
    simp only [f,← he,hs.2 v hv,sub_self]
  have hA := N.analytic_transfer hu hm hg hy (f := f) (by
    intro w hw
    filter_upwards [(hφ w hw).1] with a ha
    exact (((D a).comp (B a)).analyticAt _ |>.comp ha).fun_sub ha) hf
  refine ⟨y,hy,N.gap_of_negligible_delta hu hm hg hy hT,?_⟩
  filter_upwards [he,hs,hT,hA] with a he hs hT ha
  have he' := congrArg (D a) he.1
  have hb : D a (B a (φ a (y a))) = φ a (y a) := sub_eq_zero.mp (ha.self_of_nhds hT)
  rw [map_add,map_sub,map_sub,hb,hs.2 _ hT,map_zero] at he'
  exact ⟨by simpa [add_comm] using he',he.2⟩

end ZilberPink.Precision.Locus.MaximalSystem
