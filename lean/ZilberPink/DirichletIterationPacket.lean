import ZilberPink.DirichletWeightedComparison
import ZilberPink.DirichletCriterionExhaustion

/-!
# Smooth families of competitors on a fixed covering
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Matrix Filter Set Hermitian Cut MeasureTheory Function
open scoped Topology ContDiff Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {F Ω : Type} [Group F] [TopologicalSpace Ω] {r : ℕ}
  (X : FlatCover F Ω) (ρ : F →* Mat r) (K : Set ℂ)

structure Packet where
  metric : ℂ → FlatMetric X ρ
  smooth : ∀ (s : ℂ) (S : Sheet X) z, z ∈ K → z ∈ S.region →
    MetricGerm (fun p : Point => (metric p.1).value (S.lift p.2)) (s,z)
  fixed : ∀ t p, X.z p ∉ interior K → (metric t).value p = (metric 0).value p

variable {X ρ K}

namespace Packet

variable (P : Packet X ρ K) {U : Set ℂ} (B : Deformation U) (S : ℂ → Sheet X)
  (hS : ∀ z ∈ X.base, z ∈ (S z).region) (t : ℂ)

def field (L : Sheet X) (u : Point) := (P.metric u.1).value (L.lift u.2)

def reframe (z : ℂ) (u : Point) :=
  P.field (S ((B.e t).symm z)) (u.1,(B.e t).symm u.2)

include hS in
theorem reframe_metric (hk : K ⊆ X.base) {z : ℂ} (hz : z ∈ B.domains K t) (s : ℂ) :
    MetricGerm (P.reframe B S t z) (s,z) := by
  obtain ⟨x,hx,rfl⟩ := hz
  have h := P.smooth s (S x) x hx (hS x (hk hx))
  let g (p : Point) := (p.1,(B.e t).symm p.2)
  have hg : ContDiff ℝ ∞ g := contDiff_fst.prodMk ((B.inv t).comp contDiff_snd)
  have he : g (s,B.e t x) = (s,x) := by simp [g]
  have hf := (he.symm ▸ h : MetricGerm _ (g (s,B.e t x))).reparam hg
  unfold reframe
  rw [(B.e t).symm_apply_apply]
  exact hf

include hS in
theorem reframe_fixed (hc : IsCompact K) (hk : K ⊆ X.base) {z : ℂ}
    (hz : z ∈ frontier (B.domains K t)) (s : ℂ) :
    P.reframe B S t z (s,z) = P.reframe B S t z (t,z) := by
  rw [Deformation.domains,← (B.e t).image_frontier] at hz
  obtain ⟨x,hx,rfl⟩ := hz
  have he := (S x).proj x (hS x (hk (hc.isClosed.frontier_subset hx)))
  have hn : X.z ((S x).lift x) ∉ interior K := by rw [he]; exact hx.2
  simp only [reframe,(B.e t).symm_apply_apply,field,P.fixed _ _ hn]

include hS in
theorem reframe_transition (hk : K ⊆ X.base) {z : ℂ} (hz : z ∈ B.domains K t) :
    ∀ᶠ w in 𝓝 z, ∃ A C : Mat r, IsUnit A.det ∧ IsUnit C.det ∧
      ∀ᶠ y in 𝓝 w, ∀ s, P.reframe B S t w (s,y) = A * P.reframe B S t z (s,y) * C := by
  let g := (B.e t).symm
  have hu : g z ∈ X.base := by obtain ⟨x,hx,rfl⟩ := hz; simpa [g] using hk hx
  let L := S (g z)
  filter_upwards [(g.continuous.tendsto z).eventually (L.open_region.eventually_mem (hS _ hu)),
    (g.continuous.tendsto z).eventually (X.open_base.eventually_mem hu)] with w hw hX
  obtain ⟨a,ha⟩ := change_sheet hw (hS _ hX)
  refine ⟨(ρ a)ᴴ,ρ a,by simpa [det_conjTranspose] using unit_rep ρ a,unit_rep ρ a,?_⟩
  filter_upwards [(g.continuous.tendsto w).eventually ha] with y hy s
  change (P.metric s).value ((S (g w)).lift (g y)) = (ρ a)ᴴ * (P.metric s).value (L.lift (g y)) * ρ a
  rw [hy,Function.comp_apply,(P.metric s).equivariant]

def trials (ho : IsOpen U) (ht : t ∈ U) (hc : IsCompact K) (hk : K ⊆ X.base) (hn : volume (frontier K) = 0) :
    Trials r (B.domains K t) t where
  H := P.reframe B S t
  μ := coefficient (fun p => B.centeredMap t p.1 p.2)
  compact := hc.image (B.e t).continuous
  null := image_null _ ((B.smooth t).differentiable (by simp)) hn
  metric := fun _ hz => P.reframe_metric B S hS t hk hz t
  beltrami := fun z _ => (B.centered ho ht z).centered
  transition := by
    intro z hz
    filter_upwards [continuous_snd.continuousAt.tendsto.eventually (P.reframe_transition B S hS t hk hz)] with y hy
    obtain ⟨A,C,hA,hC,he⟩ := hy
    exact ⟨A,C,hA,hC,(continuous_snd.continuousAt.tendsto.eventually he).mono fun x hx => hx x.1⟩
  boundary := fun z hz => .of_forall fun s => P.reframe_fixed B S hS t hc hk hz s

theorem fixedTransitions (ho : IsOpen U) (ht : t ∈ U) (hc : IsCompact K) (hk : K ⊆ X.base) (hn : volume (frontier K) = 0) :
    (P.trials B S hS t ho ht hc hk hn).FixedTransitions :=
  fun _ hz => P.reframe_transition B S hS t hk hz

def price (s : ℂ) := (B.reference (P.metric s) s).total (B.domains K s)

end Packet
end
end ZilberPink.Energy.Dirichlet.Weighted
