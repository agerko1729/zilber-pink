import ZilberPink.LocalBranchMove
import ZilberPink.LocalBranchFull
import ZilberPink.EmbeddingChart

/-! # Holomorphic maps of dense rank into an embedded domain quotient -/

namespace ZilberPink.Coordinates.DomainQuotient

open ComplexGerms.LocalBranch Set Filter Function
open scoped Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n d r k l p e : ℕ}
    {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} {D : Set (polarizedFrames w a Q)}
    {M : ProjectiveModel X n} {N : ProjectiveModel Y d}
    {u v : DomainQuotient Γ D} {x : X} {y : Y}

theorem EmbeddingChart.factor_vec (L : EmbeddingChart u k) (hv : v ∈ L.region)
    {f : DomainQuotient Γ D → Vec l} (hf : Holomorphic univ v f) :
    ∃ g : Vec k → Vec l, AnalyticAt ℂ g (L.coord v) ∧ g ∘ L.coord =ᶠ[𝓝 v] f := by
  choose g ha he using fun i => L.factors v hv univ _ (hf.component i)
  refine ⟨fun t i => g i t,analyticAt_pi_iff.mpr ha,?_⟩
  filter_upwards [eventually_all.mpr he] with t ht
  exact funext fun i => ht i (mem_univ _)

/-- The coordinate rank is attained densely in every local parametrization. -/
structure BranchMap (M : ProjectiveModel X n) (Γ : Subgroup (RationalChange r))
    (D : Set (polarizedFrames w a Q)) (p : ℕ) where
  map : M.Points → DomainQuotient Γ D
  continuous : Continuous map
  charts : ∀ u : DomainQuotient Γ D, ∃ k, Nonempty (EmbeddingChart u k)
  analytic : ∀ {u k} (L : EmbeddingChart u k) {x}, map (M.point x) ∈ L.region →
    M.GermAnalytic (L.coord ∘ map ∘ M.point) x
  full : ∀ {u k} (L : EmbeddingChart u k) {x}, map (M.point x) ∈ L.region →
    ∀ {e} (A : M.LocalPlot univ x e), Full p ((L.coord ∘ map ∘ M.point) ∘ A.g) 0

namespace BranchMap

variable (P : BranchMap M Γ D p)

def val (x : X) := P.map (M.point x)

def coord (L : EmbeddingChart u k) := L.coord ∘ P.val

theorem near {s : DomainQuotient Γ D → Prop} (h : ∀ᶠ y in 𝓝 (P.val x), s y) :
    M.Near x (fun t => s (P.val t)) :=
  (M.eventually_point_iff x _).mp (P.continuous.continuousAt.eventually h)

theorem germ (L : EmbeddingChart u k) (hx : P.val x ∈ L.region) : M.GermAnalytic (P.coord L) x := P.analytic L hx

def OrderAtLeast (m : ℕ) (x : X) : Prop :=
  ∀ {v l} (L : EmbeddingChart v l), P.val x ∈ L.region → M.ThickAt p m (P.coord L) x

def HasGraph (x : X) : Prop :=
  ∀ {v l} (L : EmbeddingChart v l), P.val x ∈ L.region → M.GraphAt p (P.coord L) x

theorem order_iff (L : EmbeddingChart u k) (hx : P.val x ∈ L.region) (m : ℕ) :
    P.OrderAtLeast m x ↔ M.ThickAt p m (P.coord L) x := by
  refine ⟨fun h => h L hx,fun h _ _ L' hx' => ?_⟩
  obtain ⟨g,hg,he⟩ := L.factor_vec hx (L'.holomorphic _ hx')
  exact h.post (P.germ L hx) hg (P.near he)

theorem graph_iff (L : EmbeddingChart u k) (hx : P.val x ∈ L.region) :
    P.HasGraph x ↔ M.GraphAt p (P.coord L) x := by
  refine ⟨fun h => h L hx,fun h _ _ L' hx' => ?_⟩
  obtain ⟨g,hg,he⟩ := L.factor_vec hx (L'.holomorphic _ hx')
  obtain ⟨f,hf,he'⟩ := L'.factor_vec hx' (L.holomorphic _ hx)
  exact h.post hg hf (P.near (he.and he'))

theorem finite_order (A : M.LocalPlot univ x e) : ∃ m, ¬ P.OrderAtLeast m x := by
  obtain ⟨_,⟨L⟩⟩ := P.charts (P.val x)
  obtain ⟨m,hm⟩ := (P.full L L.mem A).finite_order ((show M.GermAnalytic (P.coord L) (A.g 0) by rw [A.center]; exact P.germ L L.mem).plot A.plot)
  exact ⟨m,fun h => hm (h L L.mem _ _ A.center A.plot)⟩

theorem order_zero : P.OrderAtLeast 0 x := by
  intro u k L hx e g hc hg
  exact thick_zero ((hc.symm ▸ P.germ L hx).plot hg)

end BranchMap
end ZilberPink.Coordinates.DomainQuotient
