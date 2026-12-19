import ZilberPink.RiemannCoverIntegral
import ZilberPink.DirichletComplex

namespace ZilberPink.RiemannCover

open Function Set Filter MeasureTheory Energy
open scoped Topology ContDiff
noncomputable section

variable {Ω : Type} [TopologicalSpace Ω] {A : PlaneAtlas Ω} {f g : Ω → ℂ}

def Field (A : PlaneAtlas Ω) (f : Ω → ℂ) : Prop :=
  ∀ x, ContDiffAt ℝ ∞ (f ∘ (A.chart x).lift) (A.proj x)

theorem Field.chart (h : Field A f) (T : PlaneChart A.proj) {x : Ω} (hx : x ∈ T.region) :
    Dirichlet.Smooth (f ∘ T.lift) (A.proj x) := by
  filter_upwards [T.open_domain.mem_nhds (T.project hx)] with z hz
  have he := (T.agree (A.chart (T.lift z)) (T.mem hz) (A.mem _)).fun_comp f
  simpa only [T.proj z hz] using (h (T.lift z)).congr_of_eventuallyEq he

theorem Field.smooth (h : Field A f) (x : Ω) :
    Dirichlet.Smooth (f ∘ (A.chart x).lift) (A.proj x) := h.chart _ (A.mem x)

theorem Field.continuous (h : Field A f) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  refine ((h x).continuousAt.comp A.cont.continuousAt).congr_of_eventuallyEq ?_
  filter_upwards [(A.chart x).open_image.mem_nhds (A.mem x)] with y hy
  exact congrArg f ((A.chart x).recover hy).symm

theorem Field.add (hf : Field A f) (hg : Field A g) : Field A (f+g) := fun x => (hf x).add (hg x)
theorem Field.sub (hf : Field A f) (hg : Field A g) : Field A (f-g) := fun x => (hf x).sub (hg x)
theorem Field.mul (hf : Field A f) (hg : Field A g) : Field A (f*g) := fun x => (hf x).mul (hg x)
theorem Field.scale (hf : Field A f) (c : ℂ) : Field A (c • f) := fun x => (hf x).const_smul c
theorem Field.star (hf : Field A f) : Field A (star f) := fun x => (hf.smooth x).conj.at
theorem Field.const (c : ℂ) : Field A (fun _ => c) := fun _ => contDiffAt_const

theorem proj_germ (A : PlaneAtlas Ω) (x : Ω) : A.proj ∘ (A.chart x).lift =ᶠ[𝓝 (A.proj x)] id :=
  Filter.Eventually.mono ((A.chart x).open_domain.mem_nhds ((A.chart x).project (A.mem x))) (A.chart x).proj

theorem Field.proj (A : PlaneAtlas Ω) : Field A A.proj :=
  fun x => contDiffAt_id.congr_of_eventuallyEq (proj_germ A x)

def W (A : PlaneAtlas Ω) (v : ℂ × ℂ) (f : Ω → ℂ) (x : Ω) : ℂ :=
  Dirichlet.W v (f ∘ (A.chart x).lift) (A.proj x)

variable (v w : ℂ × ℂ)

theorem W_chart (T : PlaneChart A.proj) {x : Ω} (hx : x ∈ T.region) :
    W A v f x = Dirichlet.W v (f ∘ T.lift) (A.proj x) :=
  Dirichlet.W_congr v (((A.chart x).agree T (A.mem x) hx).fun_comp f)

theorem W_germ (T : PlaneChart A.proj) {x : Ω} (hx : x ∈ T.region) :
    W A v f ∘ T.lift =ᶠ[𝓝 (A.proj x)] Dirichlet.W v (f ∘ T.lift) := by
  filter_upwards [T.open_domain.mem_nhds (T.project hx)] with z hz
  rw [comp_apply,W_chart v T (T.mem hz),T.proj z hz]

theorem Field.W (h : Field A f) : Field A (W A v f) :=
  fun x => ((h.smooth x).W v).at.congr_of_eventuallyEq (W_germ v _ (A.mem x))

theorem W_local {x : Ω} {c : ℂ} (h : f =ᶠ[𝓝 x] fun _ => c) : W A v f x = 0 := by
  have ht : Tendsto (A.chart x).lift (𝓝 (A.proj x)) (𝓝 x) := by
    simpa only [(A.chart x).recover (A.mem x)] using (A.chart x).cont.tendsto (A.proj x)
  exact (Dirichlet.W_congr v (h.comp_tendsto ht)).trans (Dirichlet.W_const v c)

theorem support_W : tsupport (W A v f) ⊆ tsupport f := by
  refine closure_minimal ?_ (isClosed_tsupport f)
  intro x hx
  by_contra hn
  exact hx (W_local v (notMem_tsupport_iff_eventuallyEq.mp hn))

theorem W_comm (hf : Field A f) : W A v (W A w f) = W A w (W A v f) := by
  funext x
  exact (Dirichlet.W_congr v (W_germ w _ (A.mem x))).trans
    ((Dirichlet.W_comm v w (hf.smooth x)).trans (Dirichlet.W_congr w (W_germ v _ (A.mem x))).symm)

theorem W_star (hf : Field A f) : W A v (star f) = star (W A (Dirichlet.bar v) f) :=
  funext fun x => Dirichlet.W_conj v (hf.smooth x)

theorem W_add (hf : Field A f) (hg : Field A g) : W A v (f+g) = W A v f + W A v g :=
  funext fun x => Dirichlet.W_add v (hf.smooth x) (hg.smooth x)

theorem W_sub (hf : Field A f) (hg : Field A g) : W A v (f-g) = W A v f - W A v g :=
  funext fun x => Dirichlet.W_sub v (hf.smooth x) (hg.smooth x)

theorem W_scale (hf : Field A f) (c : ℂ) : W A v (c • f) = c • W A v f :=
  funext fun x => Dirichlet.W_scale v c (hf.smooth x)

theorem W_mul (hf : Field A f) (hg : Field A g) : W A v (f*g) = W A v f * g + f * W A v g := by
  funext x
  have h := Dirichlet.W_mul v (hf.smooth x) (hg.smooth x)
  simp only [comp_apply,(A.chart x).recover (A.mem x)] at h
  exact h

def plus : ℂ × ℂ := (1,Complex.I)
def minus := Dirichlet.bar plus

theorem W_proj : W A v A.proj = fun _ => v.1 + Complex.I * v.2 := by
  funext x
  rw [W,Dirichlet.W_congr v (proj_germ A x)]
  simp [Dirichlet.W,Dirichlet.D]

@[simp] theorem W_plus_proj : W A plus A.proj = 0 := by rw [W_proj]; ext; simp [plus]
@[simp] theorem W_minus_proj : W A minus A.proj = 2 := by rw [W_proj]; ext; simp [minus,plus,Dirichlet.bar,one_add_one_eq_two]

end
end ZilberPink.RiemannCover
