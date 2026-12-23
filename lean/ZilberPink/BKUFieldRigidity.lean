import ZilberPink.BKUFieldReal
import ZilberPink.GaugeGenericTuple
import ZilberPink.BKUFieldTransport

/-!
# First-order reality is equivalent to local constancy under conjugation
-/

/-!
## Local horizontality from zero speed on an arithmetic chart

The covariant derivative of the de Rham coordinates is regular
over the extended tuple. Its vanishing at the center therefore
holds throughout a neighborhood. The comparison matrix is
invertible there, so the corresponding flat coordinates are constant.
-/

namespace ZilberPink.Coordinates

open Filter Matrix Specialization
open scoped Topology
noncomputable section

variable {m n d r : ℕ}

/-- No invertibility of the variable matrix is required. This
allows the matrix to consist of copies of a single column. -/
theorem DeRhamComparison.eventually_derivativeAt_zero {x : Vec n} {F : Chart x m}
    {Ψ S : Vec m → Mat r} (D : DeRhamComparison F.g Ψ S) (hF : F.Regular)
    (hΨ : ∀ i j, AnalyticAt ℂ (fun t => Ψ t i j) 0)
    (hd : ∀ k, derivativeAt Ψ 0 (Pi.single k 1) = 0) :
    ∀ᶠ t in 𝓝 (0 : Vec m), derivativeAt Ψ t = 0 := by
  let B := fun t k => derivativeAt D.σ t (Pi.single k 1) + D.Γ t k * D.σ t
  have hb (k i j) : RegularOverAlgebraics F.g (fun t => B t k i j) :=
    (hF.derivativeAt D.frameRegular k i j).add
      (RegularOverAlgebraics.matrix_mul (A := fun t => D.Γ t k) (D.connectionRegular k) D.frameRegular i j)
  have he : (fun t => D.c t * Ψ t) =ᶠ[𝓝 0] D.σ := D.moving
  have ha (a : Vec m → Mat r) (h : ∀ i j, AnalyticAt ℂ (fun t => a t i j) 0) :
      ∀ᶠ t in 𝓝 (0 : Vec m), ∀ i j, DifferentiableAt ℂ (fun s => a s i j) t :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (h i j).eventually_analyticAt.mono fun _ h => h.differentiableAt
  have hh : ∀ᶠ t in 𝓝 (0 : Vec m), ∀ k, B t k = D.c t * derivativeAt Ψ t (Pi.single k 1) := by
    filter_upwards [he.eventuallyEq_nhds,ha D.c D.analytic,ha Ψ hΨ,D.horizontal] with t ht hc hψ ht' k
    unfold B
    rw [←derivativeAt_congr ht,derivativeAt_mul hc hψ,ht' k,neg_mul,mul_assoc,
      show D.c t * Ψ t = D.σ t from ht.self_of_nhds]
    abel
  have h₀ (k) : B 0 k = 0 := by rw [hh.self_of_nhds k,hd,mul_zero]
  have hz : ∀ᶠ t in 𝓝 (0 : Vec m), ∀ k i j, B t k i j = 0 :=
    eventually_all.mpr fun k => eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (hb k i j).eventually_zero F.relations (by rw [h₀]; rfl)
  filter_upwards [hh,hz,(analytic_det_frame D.analytic).continuousAt.eventually_ne D.invertible]
    with t ht hz hi
  apply (Pi.basisFun ℂ (Fin m)).ext
  intro k
  rw [Pi.basisFun_apply,LinearMap.zero_apply]
  have hk : B t k = 0 := by ext i j; exact hz k i j
  rw [ht k] at hk
  rw [←nonsing_inv_mul_cancel_left (D.c t) (derivativeAt Ψ t (Pi.single k 1))
    (isUnit_iff_ne_zero.mpr hi),hk,mul_zero]

namespace FieldTransport

variable {w : Vec n} {A S : Vec d → Mat r} {u : Vec r} {C : Chart w d}
    {p : Vec m → Vec d} (F : Chart (origin w A u) m)

/-- The projected base chart need only be analytic. Regularity of
the extended chart suffices, and the projection may have any rank. -/
theorem flat_eq_const (hF : F.Regular) (D : BaseDeRham C.g A S)
    (ha : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0) (hi : (A 0).det ≠ 0)
    (hp : AnalyticAt ℂ p 0) (h₀ : p 0 = 0)
    (he : C.g ∘ p =ᶠ[𝓝 0] fun t => F.g t ∘ Fin.castAdd r)
    (hd : fderiv ℂ (flat F p) 0 = 0) :
    flat F p =ᶠ[𝓝 0] fun _ => u := by
  have hf := analytic_flat F ha hi hp h₀
  let σ : Vec m → Mat r := fun t i _ => tailColumn F t i
  let Ψ : Vec m → Mat r := fun t i _ => flat F p t i
  have hr (i : Fin (n+r)) : RegularOverAlgebraics F.g (fun t => F.g t i) := by
    simpa only [MvPolynomial.eval₂_X] using RegularOverAlgebraics.polynomial (z := F.g) (MvPolynomial.X i)
  have hc (i) : RegularOverAlgebraics F.g (fun t => C.g (p t) i) :=
    (hr (Fin.castAdd r i)).congr (he.mono fun _ h => (congrFun h i).symm)
  have hσ (i j) : RegularOverAlgebraics F.g (fun t => σ t i j) := hr (Fin.natAdd n i)
  obtain ⟨E⟩ := D.pullback hF hp h₀ C.analytic ha hi hc hσ
  change DeRhamComparison F.g Ψ (S ∘ p) at E
  have hΨ (i j) : AnalyticAt ℂ (fun t => Ψ t i j) 0 := analyticAt_pi_iff.mp hf i
  have hdiff (t : Vec m) (ht : AnalyticAt ℂ (flat F p) t) (v : Vec m) (i j : Fin r) :
      derivativeAt Ψ t v i j = fderiv ℂ (flat F p) t v i :=
    DFunLike.congr_fun (fderiv_apply ht.differentiableAt i) v
  have hd' (k) : derivativeAt Ψ 0 (Pi.single k 1) = 0 := by
    ext i j
    rw [hdiff 0 hf,hd]
    rfl
  have hz : ∀ᶠ t in 𝓝 (0 : Vec m), fderiv ℂ (flat F p) t = 0 := by
    filter_upwards [hf.eventually_analyticAt,E.eventually_derivativeAt_zero hF hΨ hd'] with t ht hh
    ext v i
    rw [←hdiff t ht v i i,hh]
    rfl
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp (hf.eventually_analyticAt.and hz)
  filter_upwards [Metric.ball_mem_nhds _ hδ] with t ht
  have hconst : flat F p t = flat F p 0 :=
    Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
      (fun _ hx => (h hx).1.differentiableAt.differentiableWithinAt)
      (fun _ hx => (h hx).2) ht (Metric.mem_ball_self hδ)
  exact hconst.trans (flat_center F h₀ hi)

end FieldTransport
end
end ZilberPink.Coordinates

/-!
## Returning from a relation chart to all coherent nearby conjugates
-/

namespace ZilberPink.Coordinates.FieldTransport

open Function Set Filter
open scoped Topology
noncomputable section

open Specialization Matrix
variable {m n d r : ℕ}

variable {w : Vec n} {A : Vec d → Mat r} {u : Vec r} {C : Chart w d}
    {p : Vec m → Vec d}

theorem parallel_of_chart (F : Chart (origin w A u) m)
    (hp : AnalyticAt ℂ p 0) (h₀ : p 0 = 0)
    (he : C.g ∘ p =ᶠ[𝓝 0] fun t => F.g t ∘ Fin.castAdd r)
    (h : flat F p =ᶠ[𝓝 0] fun _ => u) : Parallel C A u := by
  let o := origin w A u
  let g := fun z : Vec d × Vec (n+r) => z.2 ∘ F.idx - o ∘ F.idx
  have hg : Tendsto g (𝓝 (0,o)) (𝓝 0) := by
    have hc : Continuous g := (continuous_pi fun j => (continuous_apply (F.idx j)).comp continuous_snd).sub continuous_const
    simpa only [g,sub_self] using hc.tendsto (0,o)
  have hp' : Tendsto p (𝓝 0) (𝓝 0) := by simpa only [h₀] using hp.continuousAt.tendsto
  have hl : Tendsto Prod.fst (𝓝 ((0:Vec d),o)) (𝓝 0) := continuous_fst.tendsto _
  have hr : Tendsto Prod.snd (𝓝 ((0:Vec d),o)) (𝓝 o) := continuous_snd.tendsto _
  filter_upwards [hg.eventually he,hg.eventually h,hl.eventually C.coords,
    hg.eventually (hp'.eventually C.coords),hr.eventually F.recover] with z he hh h₁ h₂ hF hz
  obtain ⟨hc,σ,hσ⟩ := hz
  have hh' : F.g (g z) = z.2 := by
    apply hF
    rw [hσ]
    intro q hq
    exact (GaugeDescent.value_act o q σ).trans ((congrArg σ hq).trans (map_zero σ))
  have ht : p (g z) = z.1 := by
    have hu : C.g (p (g z)) = C.g z.1 := by simpa only [Function.comp_apply,hh',hc] using he
    rw [hu,h₁] at h₂
    exact (add_left_cancel h₂).symm
  simpa only [flat,inverseColumn,Function.comp_apply,tailColumn,ht,hh',back] using hh

end
end ZilberPink.Coordinates.FieldTransport

/-! ## The first-order criterion -/

namespace ZilberPink.Coordinates.FieldTransport

open Function Set Filter
open scoped Topology
noncomputable section

open Specialization Matrix
variable {m n d r : ℕ}

variable {w : Vec n} {A S : Vec d → Mat r} {C : Chart w d} {u : Vec r}

/-- This concerns the simultaneous arithmetic orbit of the base
and one de Rham column. The acted-on tuple is restricted to a
neighborhood of the initial tuple. -/
theorem firstOrderReal_iff_parallel (D : BaseDeRham C.g A S)
    (ha : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0) (hi : (A 0).det ≠ 0) (hu : star u = u) :
    FirstOrderReal C A u ↔ Parallel C A u := by
  refine ⟨fun h => ?_,fun h => h.firstOrderReal hu⟩
  obtain ⟨_,F,hF⟩ := exists_regular_chart (origin w A u)
  obtain ⟨p,hp,h₀,he,_⟩ := F.exists_append_projection C
  exact parallel_of_chart F hp h₀ he
    (flat_eq_const F hF D ha hi hp h₀ he (h.zero_speed ha hi hu F hp h₀ he))

end
end ZilberPink.Coordinates.FieldTransport
