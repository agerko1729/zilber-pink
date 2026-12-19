import ZilberPink.BranchMap

/-!
# The obstruction from two local branches of the same period
-/

namespace ZilberPink.Coordinates.DomainQuotient

open ComplexGerms.LocalBranch Set Filter Function
open scoped Topology

variable {d e r k p : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} {D : Set (polarizedFrames w a Q)}
    {u : DomainQuotient Γ D} {x : Vec d} {y : Vec e}
    {f : Vec d → DomainQuotient Γ D} {g : Vec e → DomainQuotient Γ D} {Z : Set (DomainQuotient Γ D)}

/-- A common analytic graph containing both image germs. -/
def CommonGraph (p : ℕ) (F : Vec d → Vec k) (x : Vec d) (G : Vec e → Vec k) (y : Vec e) : Prop :=
  ∃ (q : Vec k → Vec p) (ψ : Vec p → Vec k), AnalyticAt ℂ q (F x) ∧ AnalyticAt ℂ ψ (q (F x)) ∧
    F =ᶠ[𝓝 x] ψ ∘ (q ∘ F) ∧ G =ᶠ[𝓝 y] ψ ∘ (q ∘ G)

def BadPair (p : ℕ) (f : Vec d → DomainQuotient Γ D) (x : Vec d)
    (g : Vec e → DomainQuotient Γ D) (y : Vec e) : Prop :=
  ∃ (u : DomainQuotient Γ D) (k : ℕ) (L : EmbeddingChart u k), f x ∈ L.region ∧
    ¬ CommonGraph p (L.coord ∘ f) x (L.coord ∘ g) y

theorem CommonGraph.graph {F : Vec d → Vec k} {G : Vec e → Vec k} (h : CommonGraph p F x G y) :
    Graph p F x := by
  obtain ⟨q,ψ,hq,hψ,he,_⟩ := h
  exact ⟨q,hq,ψ,hψ,he⟩

theorem CommonGraph.transfers {F : Vec d → Vec k} {G : Vec e → Vec k}
    (h : CommonGraph p F x G y) (hf : AnalyticAt ℂ F x) (hg : ContinuousAt G y)
    (hd : Full p F x) (he : G y = F x) {q : Vec k → Vec p} {ψ : Vec p → Vec k}
    (hq : AnalyticAt ℂ q (F x)) (hψ : AnalyticAt ℂ ψ (q (F x))) (hh : F =ᶠ[𝓝 x] ψ ∘ (q ∘ F)) :
    G =ᶠ[𝓝 y] ψ ∘ (q ∘ G) := by
  obtain ⟨a,b,ha,hb,h₁,h₂⟩ := h
  have h₃ := hd.identifies hf ha hb h₁ analyticAt_id (hψ.comp hq) hh
  have h₄ := ha.continuousAt.eventually h₃
  rw [← he] at h₄
  filter_upwards [h₂,hg.eventually h₄] with t ht hv
  exact ht.trans (hv.trans (congrArg (ψ ∘ q) ht.symm))

theorem BadPair.not_regular (h : BadPair p f x g y) (he : g y = f x)
    (hf : ContinuousAt f x) (hg : ContinuousAt g y)
    (hz : ∀ᶠ t in 𝓝 x, f t ∈ Z) (hz' : ∀ᶠ t in 𝓝 y, g t ∈ Z) : ¬ Regular Z (f x) p := by
  rintro hr
  obtain ⟨u,k,L,hL,hn⟩ := h
  obtain ⟨ψ,q,hψ,hq,h₀,h₁,h₂⟩ := (L.regular_iff hL hz.self_of_nhds p).mp hr
  have hq₀ : q (L.coord (f x)) = 0 := h₀ ▸ h₁.self_of_nhds.2
  have hh : ∀ᶠ t in 𝓝 (f x), t ∈ Z → L.coord t = ψ (q (L.coord t)) := by
    filter_upwards [L.isOpen.mem_nhds hL,(L.continuous _ hL).eventually h₂] with t ht hu hv
    exact (hu ⟨t,⟨hv,ht⟩,rfl⟩).symm
  have hu := hz.mp (hf.eventually hh)
  rw [← he] at hh
  exact hn ⟨q,ψ,hq,hq₀.symm ▸ hψ,hu,hz'.mp (hg.eventually hh)⟩

end ZilberPink.Coordinates.DomainQuotient
