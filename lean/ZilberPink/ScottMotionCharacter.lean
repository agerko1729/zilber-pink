import ZilberPink.ScottMotionData
import ZilberPink.ScottMotionConstancy
import ZilberPink.ReturnTraceShort

/-! Every finite set of paths admits a common conjugator at sufficiently close arithmetic conjugates. -/

namespace ZilberPink.ScottMotion

open Set Filter Function Matrix Coordinates Fuchsian
open PlaneVariation PlaneFlag Infinitesimal AffineLine PathCover
open RiemannCover.Inertia Physical ConjugateReturn LogDegree MeridianLimit
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open Energy.Characters

variable {r m k l : ℕ} {P : Finset ℂ} {x : punctured P} {p : Vec m} {C : Specialization.Chart p k}
    {V : Variation (model P) r} {A : Vec k → ℂ → Mat r} {u : Vec k → Fin l → ℂ} {L : Vec k → Mat r}
    {R : Realization V (A 0)} {d : Fin r → ℤ} {hn : NormalSplit P (A 0) d}

variable (H : ChartData (A:=A) C R x L u) (hm : CountableMotion R hn x)

include H hm in
theorem ChartData.constant_trace (γ : Path x x) :
    ∀ᶠ t in 𝓝 0, (returnMatrix (A t) γ (L t)).trace = (returnMatrix (A 0) γ (L 0)).trace := by
  obtain ⟨K,hK,h⟩ := hm (.fromPath (.mk γ))
  have ha : AnalyticAt ℂ (fun t => (returnMatrix (A t) γ (L t)).trace) 0 :=
    ((traceLinearMap (Fin r) ℂ ℂ).toContinuousLinearMap.analyticAt _).comp (H.analytic_return γ)
  apply constant_of_countable C hK ha
  filter_upwards [H.slides hn {γ} (finite_singleton _)] with t ht he
  obtain ⟨σ,hσ⟩ := he
  obtain ⟨y,e,hy,hs,hm,hh⟩ := ht σ hσ
  rw [hh γ (mem_singleton _)]
  exact h σ y e hy hs hm

theorem finite_paths (P : Finset ℂ) (x : punctured P) (r : ℕ) :
    ∃ S : Set (Path x x), S.Finite ∧ ∀ ρ τ : FundamentalGroup (punctured P) x →* Mat r,
      (∀ γ ∈ S, (ρ (.fromPath (.mk γ))).trace = (τ (.fromPath (.mk γ))).trace) →
      ∀ g, (ρ g).trace = (τ g).trace := by
  obtain ⟨S,hs,hg⟩ := exists_generating_loops P x
  let f := fun γ : Path x x => FundamentalGroup.fromPath (.mk γ)
  have he : Surjective f := fun g => Path.Homotopic.Quotient.mk_surjective g.toPath
  choose a ha using he
  refine ⟨a '' Energy.tests (f '' S) (2*r^2),(Energy.finite_tests (hs.image _) _).image _,fun ρ τ h => ?_⟩
  apply Energy.trace_eq_of_short ρ τ hg
  intro w hw hl
  have ht := h _ (mem_image_of_mem a (show w.prod ∈ Energy.tests (f '' S) (2*r^2) from ⟨w,hw,hl,rfl⟩))
  change (ρ (f (a w.prod))).trace = (τ (f (a w.prod))).trace at ht
  rwa [ha] at ht

include H in
theorem ChartData.joint_of_finite (hn : NormalSplit P (A 0) d)
    (B : Set (Path x x)) (hB : B.Finite)
    (ht : ∀ ρ τ : FundamentalGroup (punctured P) x →* Mat r,
      (∀ γ ∈ B, (ρ (.fromPath (.mk γ))).trace = (τ (.fromPath (.mk γ))).trace) →
      ∀ g, (ρ g).trace = (τ g).trace)
    (hc : ∀ γ ∈ B, ∀ᶠ t in 𝓝 0, (returnMatrix (A t) γ (L t)).trace = (returnMatrix (A 0) γ (L 0)).trace)
    (S : Set (Path x x)) (hs : S.Finite) :
    ∀ᶠ t in 𝓝 0, (∃ σ : ArithmeticAut, σ ∘ p = C.g t) →
      ∃ M : Mat r, M.det ≠ 0 ∧ ∀ γ ∈ S, returnMatrix (A t) γ (L t) * M = M * returnMatrix (A 0) γ (L 0) := by
  have hf : ∀ᶠ t in 𝓝 0, ∀ γ ∈ B, (returnMatrix (A t) γ (L t)).trace = (returnMatrix (A 0) γ (L 0)).trace :=
    (eventually_all_finite hB).mpr hc
  filter_upwards [hf,H.slides hn (S ∪ B) (hs.union hB)] with t hf he hσ
  obtain ⟨σ,hσ⟩ := hσ
  obtain ⟨y,e,hy,_,_,he⟩ := he σ hσ
  let ρ := V.loopMatrices (classicalLine P) x
  let τ := moved R hn σ e
  have hj : ∀ g, (ρ g).trace = (τ g).trace := by
    apply ht
    intro γ hγ
    have hh := hf γ hγ
    rw [H.central γ,he γ (Or.inr hγ)] at hh
    exact hh.symm
  haveI : (Arithmetic.matrixRep ρ).IsSemisimpleRepresentation := semi_loops ⟨P,x⟩ V
  obtain ⟨M,hM,h⟩ := Arithmetic.matrix_match_of_trace ρ τ hj (moved_span R hn σ e hy)
  exact ⟨M,hM,fun γ hγ => by rw [he γ (Or.inl hγ),H.central γ];exact h _⟩

include H in
theorem ChartData.joint_of_constant (hn : NormalSplit P (A 0) d)
    (hc : ∀ γ : Path x x, ∀ᶠ t in 𝓝 0, (returnMatrix (A t) γ (L t)).trace = (returnMatrix (A 0) γ (L 0)).trace)
    (S : Set (Path x x)) (hs : S.Finite) :
    ∀ᶠ t in 𝓝 0, (∃ σ : ArithmeticAut, σ ∘ p = C.g t) →
      ∃ M : Mat r, M.det ≠ 0 ∧ ∀ γ ∈ S, returnMatrix (A t) γ (L t) * M = M * returnMatrix (A 0) γ (L 0) := by
  obtain ⟨B,hB,ht⟩ := finite_paths P x r
  exact H.joint_of_finite hn B hB ht (fun γ _ => hc γ) S hs

include H hm in
theorem ChartData.joint_conjugator (S : Set (Path x x)) (hs : S.Finite) :
    ∀ᶠ t in 𝓝 0, (∃ σ : ArithmeticAut, σ ∘ p = C.g t) →
      ∃ M : Mat r, M.det ≠ 0 ∧ ∀ γ ∈ S, returnMatrix (A t) γ (L t) * M = M * returnMatrix (A 0) γ (L 0) :=
  H.joint_of_constant hn (H.constant_trace hm) S hs

end
end ZilberPink.ScottMotion
