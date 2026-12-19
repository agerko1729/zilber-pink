import ZilberPink.BranchMap
import ZilberPink.WallPlotSource

/-! # Testing minor orders on arbitrary holomorphic parameter spaces -/

namespace ZilberPink.Coordinates.DomainQuotient

open ComplexGerms.LocalBranch Set Filter Function
open scoped Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n d r k l p e : ℕ}
    {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} {D : Set (polarizedFrames w a Q)}
    {M : ProjectiveModel X n} {N : ProjectiveModel Y d}
    {u v : DomainQuotient Γ D} {x : X} {y : Y}

namespace BranchMap

variable (P : BranchMap M Γ D p) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → X} {z : E} {m : ℕ}

def SourceOrder (m : ℕ) (f : E → X) (z : E) : Prop :=
  ∀ {v l} (L : EmbeddingChart v l), P.val (f z) ∈ L.region →
    ∀ (e : ℕ) (q : Vec e → E), AnalyticAt ℂ q 0 → q 0 = z → Thick p m (P.coord L ∘ f ∘ q) 0

theorem sourceOrder_of (hf : M.AnalyticSource f z) (h : P.OrderAtLeast m (f z)) : P.SourceOrder m f z := by
  intro v l L hL e q hq h₀
  exact h L hL e _ (congrArg f h₀) (hf q hq h₀)

theorem order_of_sourceOrder (h : P.SourceOrder m f z)
    (he : ∀ (e : ℕ) (g : Vec e → X), g 0 = f z → M.Plot g →
      ∃ q : Vec e → E, AnalyticAt ℂ q 0 ∧ q 0 = z ∧ f ∘ q =ᶠ[𝓝 0] g) : P.OrderAtLeast m (f z) := by
  intro v l L hL e g hc hg
  obtain ⟨q,hq,h₀,he⟩ := he e g hc hg
  exact (h L hL _ q hq h₀).congr (he.mono fun _ ht => congrArg (P.coord L) ht)

theorem sourceOrder_iff (hf : M.AnalyticSource f z) {g : Vec e → E} (hg : AnalyticAt ℂ g 0) (h₀ : g 0 = z)
    (L : EmbeddingChart u k) (hL : P.val (f z) ∈ L.region)
    (he : ∃ q : E → Vec e, AnalyticAt ℂ q z ∧ q z = 0 ∧ g ∘ q =ᶠ[𝓝 z] id) :
    P.SourceOrder m f z ↔ Thick p m (P.coord L ∘ f ∘ g) 0 := by
  refine ⟨fun h => h L hL _ _ hg h₀,fun h _ _ R hR l a ha ha₀ => ?_⟩
  obtain ⟨q,hq,hq₀,he⟩ := he
  let F := P.coord L ∘ f ∘ g
  have hF : AnalyticAt ℂ F 0 := (P.germ L (by simpa only [comp_apply,h₀] using hL)).plot (hf _ hg h₀)
  have hq' : (q ∘ a) 0 = 0 := (congrArg q ha₀).trans hq₀
  have h' : Thick p m F ((q ∘ a) 0) := by rwa [hq']
  have hb : Thick p m (P.coord L ∘ f ∘ a) 0 := by
    apply (h'.pre (by rwa [hq']) (hq.comp_of_eq ha ha₀)).congr
    rw [← ha₀] at he
    exact (ha.continuousAt.eventually he).mono fun _ ht => congrArg (P.coord L ∘ f) ht
  obtain ⟨j,hj,hv⟩ := L.factor_vec hL (R.holomorphic _ hR)
  have hh := hf a ha ha₀
  have hu : (f ∘ a) 0 = f z := congrArg f ha₀
  have hv' : M.Near ((f ∘ a) 0) (fun y => j (P.coord L y) = P.coord R y) := by
    rw [hu]
    exact P.near hv
  exact (hb.post (show AnalyticAt ℂ j ((P.coord L ∘ f ∘ a) 0) by change AnalyticAt ℂ j (P.coord L ((f ∘ a) 0));rwa [hu])
    ((P.germ L (by rwa [hu])).plot hh)).congr (hh.eventually_of_near hv')

end BranchMap
end ZilberPink.Coordinates.DomainQuotient
