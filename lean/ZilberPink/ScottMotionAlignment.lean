import ZilberPink.ScottMotionIntertwiner
import ZilberPink.ScottMotionCharacter

/-! Near-identity comparison on the entire local coefficient chart. -/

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

private theorem closed_near_intertwiners {I : Type} (T : I → Mat r) {K : Set (Mat r)} (hk : IsCompact K) :
    IsClosed {Y : I → Mat r | ∃ M ∈ K, M ∈ intertwiners T Y} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro Y hY
  have he : ∀ᶠ Z in 𝓝 Y, ∀ M ∈ K, M ∉ intertwiners T Z := by
    apply hk.eventually_forall_of_forall_eventually
    intro M hM
    exact (closed_intertwiners T).isOpen_compl.eventually_mem (x:=(Y,M)) (fun h => hY ⟨M,hM,h⟩)
  exact he.mono fun _ h ⟨M,hM,hg⟩ => h M hM hg

variable (H : ChartData (A:=A) C R x L u) (hm : CountableMotion R hn x)

include H in
theorem ChartData.align_of_finite (hn : NormalSplit P (A 0) d)
    (B : Set (Path x x)) (hB : B.Finite)
    (ht : ∀ ρ τ : FundamentalGroup (punctured P) x →* Mat r,
      (∀ γ ∈ B, (ρ (.fromPath (.mk γ))).trace = (τ (.fromPath (.mk γ))).trace) →
      ∀ g, (ρ g).trace = (τ g).trace)
    (hc : ∀ γ ∈ B, ∀ᶠ t in 𝓝 0, (returnMatrix (A t) γ (L t)).trace = (returnMatrix (A 0) γ (L 0)).trace)
    (S : Set (Path x x)) (hs : S.Finite) {U : Set (Mat r)} (hU : U ∈ 𝓝 (1 : Mat r)) :
    ∀ᶠ t in 𝓝 0, ∃ M ∈ U, M.det ≠ 0 ∧
      ∀ γ ∈ S, returnMatrix (A t) γ (L t) * M = M * returnMatrix (A 0) γ (L 0) := by
  let F := fun (t : Vec k) (γ : S) => returnMatrix (A t) γ.val (L t)
  letI := hs.fintype
  have hf : AnalyticAt ℂ F 0 := analyticAt_pi_iff.mpr fun i => H.analytic_return i.val
  have hD : ∀ᶠ M in 𝓝 (1 : Mat r), M.det ≠ 0 := continuous_id.matrix_det.continuousAt.eventually_ne (by simp)
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp (inter_mem hU hD)
  let K := Metric.closedBall (1:Mat r) (ε/2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have h₀ : K ∈ 𝓝 (1:Mat r) := Metric.closedBall_mem_nhds _ (half_pos hε)
  have hKU := (Metric.closedBall_subset_ball (half_lt_self hε)).trans h
  have hg : ∀ᶠ t in 𝓝 0, (∃ σ : ArithmeticAut, σ ∘ p = C.g t) → ∃ M ∈ K, M ∈ intertwiners (F 0) (F t) := by
    filter_upwards [H.joint_of_finite hn B hB ht hc S hs,
      hf.continuousAt.eventually (near_intertwiner (F 0) h₀)] with t ht he hσ
    obtain ⟨M,hM,hh⟩ := ht hσ
    exact he ⟨M,fun i => hh i.val i.property,hM⟩
  have ht := closed_on_chart C (closed_near_intertwiners (F 0) hK)
    (hf.eventually_analyticAt.mono fun _ h => h.continuousAt) hg
  filter_upwards [ht] with t ht
  obtain ⟨M,hM,hh⟩ := ht
  obtain ⟨hu,hd⟩ := hKU hM
  exact ⟨M,hu,hd,fun γ hγ => hh ⟨γ,hγ⟩⟩

include H in
theorem ChartData.align_of_constant (hn : NormalSplit P (A 0) d)
    (hc : ∀ γ : Path x x, ∀ᶠ t in 𝓝 0, (returnMatrix (A t) γ (L t)).trace = (returnMatrix (A 0) γ (L 0)).trace)
    (S : Set (Path x x)) (hs : S.Finite) {U : Set (Mat r)} (hU : U ∈ 𝓝 (1 : Mat r)) :
    ∀ᶠ t in 𝓝 0, ∃ M ∈ U, M.det ≠ 0 ∧
      ∀ γ ∈ S, returnMatrix (A t) γ (L t) * M = M * returnMatrix (A 0) γ (L 0) := by
  obtain ⟨B,hB,ht⟩ := finite_paths P x r
  exact H.align_of_finite hn B hB ht (fun γ _ => hc γ) S hs hU

include H hm in
theorem ChartData.align (S : Set (Path x x)) (hs : S.Finite) {U : Set (Mat r)} (hU : U ∈ 𝓝 (1 : Mat r)) :
    ∀ᶠ t in 𝓝 0, ∃ M ∈ U, M.det ≠ 0 ∧
      ∀ γ ∈ S, returnMatrix (A t) γ (L t) * M = M * returnMatrix (A 0) γ (L 0) :=
  H.align_of_constant hn (H.constant_trace hm) S hs hU

/-- A single matrix compares all the stated return paths, and it can be taken
arbitrarily close to the identity throughout a sufficiently small neighborhood. -/
theorem align (R : Realization V (A 0)) (hn : NormalSplit P (A 0) d)
    (hx : IsAlgebraic ℚ x.val) (h₀ : initial x R = L 0) (hL : AnalyticAt ℂ L 0)
    (hv : ContinuousAt u 0) (hi : Injective (u 0)) (hp : Finset.univ.image (u 0) = P)
    (ha : ∀ z ∉ P, AnalyticAt ℂ (uncurry A) (0,z))
    (he : ∀ᶠ t in 𝓝 0, ∀ σ : ArithmeticAut, σ ∘ p = C.g t →
      A t = conjugate σ (A 0) ∧ u t = σ ∘ u 0 ∧ L t = σ.toRingHom.mapMatrix (L 0))
    (hm : CountableMotion R hn x) (S : Set (Path x x)) (hS : S.Finite) {U : Set (Mat r)} (hU : U ∈ 𝓝 (1 : Mat r)) :
    ∀ᶠ t in 𝓝 0, ∃ M ∈ U, M.det ≠ 0 ∧
      ∀ γ ∈ S, returnMatrix (A t) γ (L t) * M = M * returnMatrix (A 0) γ (L 0) :=
  (⟨hx,h₀,hL,hv,hi,hp,ha,he⟩ : ChartData (A:=A) C R x L u).align hm S hS hU

end
end ZilberPink.ScottMotion
