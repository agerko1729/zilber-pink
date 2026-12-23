import ZilberPink.SpinLoopRelation
import ZilberPink.SpinLoopRelated
import ZilberPink.PlaneBranchLoops
import ZilberPink.MotionSpectrumWord
import ZilberPink.EllipticMotionConclusion
import ZilberPink.SpectrumPullPowers

/-! Ordinary algebraic trace spectra of ternary systems linked to elliptic systems by a moving algebraic branch. -/

/-! A varying conic line detects the return up to a sixth root of unity. -/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Infinitesimal Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {U : Mat 3} {V : Mat 2}

theorem scalar_return {j : Fin 3} {G : ℂ → Mat 3} {H : ℂ → Mat 2} {t : ℂ}
    (ha : AnalyticAt ℂ (fun s => tau (H s)) t) (hd : deriv (fun s => tau (H s)) t ≠ 0)
    (h : ∀ᶠ s in 𝓝 t, Related j (G s) (H s) ∧ Related j (G s*U) (H s*V) ∧
      ((H s)⁻¹) 1 0 ≠ 0 ∧ (G s).det ≠ 0) (hu : U.det^2 = 1) (hv : V.det^2 = 1) :
    ∃ c : ℂ, c^6 = 1 ∧ U = c • sym V := by
  have hn : V.det ≠ 0 := by intro h; simp [h] at hv
  let c := (U * sym V⁻¹) 2 2
  have hc : U * sym V⁻¹ = c • (1 : Mat 3) :=
    scalar_of_axis ha hd (h.mono fun _ h => h.1.axis_preserved h.2.1 h.2.2.1 h.2.2.2)
  have he : U = c • sym V := by
    have h := congrArg (fun T => T * sym V) hc
    simpa only [mul_assoc,←sym_mul,nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hn),sym_one,mul_one,
      smul_mul_assoc,one_mul] using h
  refine ⟨c,?_,he⟩
  rw [he,det_smul,Fintype.card_fin,sym_det] at hu
  rw [show (c^3 * V.det^3)^2 = c^6 * (V.det^2)^3 by ring,hv,one_pow,mul_one] at hu
  exact hu

theorem algebraic_trace {c : ℂ} (hc : c^6 = 1) (he : U = c • sym V) (hv : V.det^2 = 1)
    (ht : IsAlgebraic ℚ V.trace) : IsAlgebraic ℚ U.trace := by
  have h : (sym V).trace = V.trace^2 - V.det := by
    simp [sym,Matrix.trace,Fin.sum_univ_two,Fin.sum_univ_three,det_fin_two];ring
  have ha : IsAlgebraic ℚ c := IsAlgebraic.of_pow (n:=6) (by decide) (hc.symm ▸ isAlgebraic_one)
  have hd : IsAlgebraic ℚ V.det := IsAlgebraic.of_pow (n:=2) (by decide) (hv.symm ▸ isAlgebraic_one)
  rw [he,trace_smul,h]
  exact ha.mul ((ht.pow 2).sub hd)

end
end ZilberPink.Fuchsian.SpinSquare

/-! A common power of each ternary monodromy element is a projective elliptic symmetric square. -/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Infinitesimal Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open PathCover ScottMotion

def Determinants {r : ℕ} (P : Finset ℂ) (A : ℂ → Mat r) : Prop :=
  ∀ (x : punctured P) (γ : Path x x) (M : Mat r), M.det ≠ 0 → (returnMatrix A γ M).det^2 = 1

variable {P Q : Finset ℂ} {A : ℂ → Mat 3} {B : ℂ → Mat 2} (J : Branch P Q A B)

theorem Branch.paired_powers (ha : AnalyticOnNhd ℂ A (punctured P)) (hb : AnalyticOnNhd ℂ B (punctured Q))
    (hd : Determinants P A) (he : Determinants Q B) :
    ∃ (x : punctured P) (y : punctured Q) (hu : (J.G x.val).det ≠ 0) (hv : (J.H y.val).det ≠ 0) (n : ℕ),
      0 < n ∧ ∀ g : FundamentalGroup (punctured P) x, ∃ (w : FundamentalGroup (punctured Q) y) (c : ℂ),
        c^6 = 1 ∧ returnRep ha x hu (g^n) = c • sym (returnRep hb y hv w) := by
  let G := fun t => J.G (J.x+t)
  let H := J.H ∘ J.f
  let u := fun t => tau (H t)
  have hc : Continuous (fun t : ℂ => J.x+t) := continuous_const.add continuous_id
  have hx : Tendsto (fun t : ℂ => J.x+t) (𝓝 0) (𝓝 J.x) := by simpa using hc.tendsto 0
  have hG : AnalyticAt ℂ G 0 := (analytic_of_linear J.linearG).comp_of_eq
    (analyticAt_const.add analyticAt_id) (add_zero J.x)
  have hH : AnalyticAt ℂ H 0 := (analytic_of_linear J.linearH).comp J.hf
  have hT := LogDegree.analytic_entry (LogDegree.analytic_inverse hH J.detH)
  have ht : AnalyticAt ℂ u 0 := (hT 0 0).div (hT 1 0) J.denom
  have hp : ∀ᶠ t in 𝓝 (0:ℂ), (G t).det ≠ 0 ∧ (H t).det ≠ 0 ∧ ((H t)⁻¹) 1 0 ≠ 0 ∧ Related J.j (G t) (H t) := by
    have hg : ContinuousAt (fun t => (G t).det) 0 := continuous_id.matrix_det.continuousAt.comp hG.continuousAt
    have hh : ContinuousAt (fun t => (H t).det) 0 := continuous_id.matrix_det.continuousAt.comp hH.continuousAt
    exact (hg.eventually_ne (by simpa [G] using J.detG)).and ((hh.eventually_ne J.detH).and
      (((hT 1 0).continuousAt.eventually_ne J.denom).and J.relation))
  have hg := PlaneBranch.exists_loops J.hx J.hy J.hf J.hp J.eqn
  have hl := (hx.eventually J.linearG.eventually_nhds).and (J.hf.continuousAt.eventually J.linearH.eventually_nhds)
  obtain ⟨t,⟨x,y,hx',hy',n,hn,hg⟩,⟨h₁,h₂⟩,ht',hm,hr⟩ :=
    (hg.and_eventually (hl.and (ht.eventually_analyticAt.and ((ht.deriv.continuousAt.eventually_ne J.moving).and
      hp.eventually_nhds)))).exists
  rw [←hx'] at h₁
  rw [←hy'] at h₂
  have hu : (J.G x.val).det ≠ 0 := by rw [hx'];exact hr.self_of_nhds.1
  have hv : (J.H y.val).det ≠ 0 := by rw [hy'];exact hr.self_of_nhds.2.1
  refine ⟨x,y,hu,hv,n,hn,fun g => ?_⟩
  obtain ⟨γ,δ,L,hγ,hL,h₀,h₃⟩ := hg g
  let U := returnMatrix A γ (J.G x.val)
  let V := returnMatrix B δ (J.H y.val)
  have hv' : V.det^2 = 1 := he y δ _ hv
  have hv'' : V.det ≠ 0 := by intro h; simp [h] at hv'
  have hminus : Tendsto (fun s : ℂ => s-J.x) (𝓝 x.val) (𝓝 t) := by
    simpa [hx'] using (continuous_id.sub continuous_const : Continuous (fun s : ℂ => s-J.x)).tendsto x.val
  have hplus : Tendsto (fun s : ℂ => J.x+s) (𝓝 t) (𝓝 x.val) := by rw [hx'];exact hc.tendsto _
  have hh : ∀ᶠ s in 𝓝 x.val, Related J.j (J.G s) (J.H (J.f (s-J.x))) := by
    filter_upwards [hminus.eventually hr] with s hs
    simpa [G,H] using hs.2.2.2
  have hf := related_return ha hb γ δ L hL h₀ (h₃.trans h₀) h₁ h₂ hu hv hv'' hh
  have hk : ∀ᶠ s in 𝓝 t, Related J.j (G s) (H s) ∧ Related J.j (G s*U) (H s*V) ∧
      ((H s)⁻¹) 1 0 ≠ 0 ∧ (G s).det ≠ 0 := by
    filter_upwards [hr,hplus.eventually hf] with s hs hf
    exact ⟨hs.2.2.2,by simpa [G,H,U,V] using hf,hs.2.2.1,hs.1⟩
  obtain ⟨c,hc,he⟩ := scalar_return ht' hm hk (hd x γ _ hu) hv'
  refine ⟨.fromPath (.mk δ),c,hc,?_⟩
  rw [←hγ,returnRep_loop,returnRep_loop]
  exact he

end
end ZilberPink.Fuchsian.SpinSquare

/-! ## Transfer of the trace spectrum -/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Infinitesimal Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open PathCover ScottMotion AffineLine ConjugateReturn
variable {P Q : Finset ℂ} {A : ℂ → Mat 3} {B : ℂ → Mat 2}

theorem Branch.transfer_spectrum (h : Branch P Q A B)
    (ha : AnalyticOnNhd ℂ A (punctured P)) (hb : AnalyticOnNhd ℂ B (punctured Q))
    (hd : Determinants P A) (he : Determinants Q B)
    (hs : ∀ y : punctured Q, spectrumAt Q y.val B ⊆ {t | IsAlgebraic ℚ t}) (v : punctured P) :
    spectrumAt P v.val A ⊆ {t | IsAlgebraic ℚ t} := by
  obtain ⟨x,y,hu,hv,n,hn,hpow⟩ := h.paired_powers ha hb hd he
  let U := returnRep ha x hu
  let V := returnRep hb y hv
  have hp (g : FundamentalGroup (punctured P) x) : IsAlgebraic ℚ (U (g^n)).trace := by
    obtain ⟨w,c,hc,hm⟩ := hpow g
    have hh : (V w).det^2 = 1 := by
      obtain ⟨δ,hδ⟩ := Path.Homotopic.Quotient.mk_surjective w.toPath
      change FundamentalGroup.fromPath (.mk δ) = w at hδ
      rw [←hδ,show V = returnRep hb y hv from rfl,returnRep_loop]
      exact he y δ _ hv
    have hj : IsAlgebraic ℚ (V w).trace := by
      apply hs y
      rw [spectrumAt_eq_range y hb hv]
      exact mem_range_self w
    exact algebraic_trace hc hm hh hj
  rw [spectrumAt_change ha v x,spectrumAt_eq_range x ha hu]
  rintro _ ⟨g,rfl⟩
  change IsAlgebraic ℚ (U g).trace
  apply AdjointMotion.algebraic_trace_of_power_moments hn
  intro i
  rw [AdjointMotion.moments,←pow_mul,Nat.mul_comm,pow_mul,←map_pow,←map_pow]
  exact hp _

theorem determinants_conjugate {r : ℕ} {V : Variation (model P) r} {A : ℂ → Mat r}
    (R : Realization V A) (hA : LogarithmicEnds P A) (σ : ArithmeticAut) :
    Determinants (P.image σ) (conjugate σ A) := by
  intro x γ M hM
  have he : σ.symm x.val ∉ P := fun h => x.property (Finset.mem_image.mpr ⟨_,h,σ.apply_symm_apply _⟩)
  exact EllipticMotion.det_square R hA he Subset.rfl (σ.apply_symm_apply _) hM γ

theorem Branch.algebraic_spectrum {V : Variation (model P) 3} {W : Variation (model Q) 2} {σ : ArithmeticAut}
    (h : Branch (P.image σ) (Q.image σ) (conjugate σ A) (conjugate σ B))
    (R : Realization V A) (hA : LogarithmicEnds P A)
    (S : Realization W B) (hB : LogarithmicEnds Q B) (y : punctured (P.image σ)) :
    spectrumAt (P.image σ) y.val (conjugate σ A) ⊆ {u : ℂ | IsAlgebraic ℚ u} := by
  refine h.transfer_spectrum (EllipticMotion.analytic_conjugates (R.regular_of_logarithmicEnds hA) σ)
    (EllipticMotion.analytic_conjugates (S.regular_of_logarithmicEnds hB) σ)
    (determinants_conjugate R hA σ) (determinants_conjugate S hB σ) ?_ y
  intro v t ht
  obtain ⟨i,rfl⟩ := EllipticMotion.integral_spectra S hB le_rfl σ v ht
  simpa using (isAlgebraic_algebraMap (A:=ℂ) (i:ℚ))

end
end ZilberPink.Fuchsian.SpinSquare
