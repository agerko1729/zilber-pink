import ZilberPink.RiemannCoverField
import Mathlib.MeasureTheory.Function.L2Space

namespace ZilberPink.RiemannCover

open Function Set Filter MeasureTheory Energy
open scoped Topology ContDiff
noncomputable section

variable {Ω : Type} [TopologicalSpace Ω] {A : PlaneAtlas Ω} {f g : Ω → ℂ}

def tests (A : PlaneAtlas Ω) : Submodule ℂ (Ω → ℂ) where
  carrier := {f | Field A f ∧ HasCompactSupport f}
  zero_mem' := ⟨Field.const 0,HasCompactSupport.zero⟩
  add_mem' h k := ⟨h.1.add k.1,h.2.add k.2⟩
  smul_mem' c f h := by
    refine ⟨h.1.scale c,?_⟩
    change HasCompactSupport ((fun _ : Ω => c) * f)
    exact h.2.mul_left

theorem test_mul (hf : Field A f) (hg : g ∈ tests A) : f*g ∈ tests A :=
  ⟨hf.mul hg.1,hg.2.mul_left⟩

theorem test_star (hf : f ∈ tests A) : star f ∈ tests A :=
  ⟨hf.1.star,hf.2.of_isClosed_subset (isClosed_tsupport _) (closure_mono fun _ hx he => hx (by simp [he]))⟩

theorem test_W (v : ℂ × ℂ) (hf : f ∈ tests A) : W A v f ∈ tests A :=
  ⟨hf.1.W v,hf.2.of_isClosed_subset (isClosed_tsupport _) (support_W v)⟩

def diff (A : PlaneAtlas Ω) (v : ℂ × ℂ) : tests A →ₗ[ℂ] tests A where
  toFun f := ⟨_,test_W v f.property⟩
  map_add' f g := Subtype.ext (W_add v f.property.1 g.property.1)
  map_smul' c f := Subtype.ext (W_scale v f.property.1 c)

def times (hf : Field A f) : tests A →ₗ[ℂ] tests A where
  toFun g := ⟨_,test_mul hf g.property⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (mul_smul_comm _ _ _)

variable [MeasurableSpace Ω] [BorelSpace Ω] [T2Space Ω]

theorem integrable_test (hf : f ∈ tests A) : Integrable f A.area := by
  haveI := A.euclidean_area.locallyFinite
  exact hf.1.continuous.integrable_of_hasCompactSupport hf.2

theorem lp_test (hf : f ∈ tests A) : MemLp f 2 A.area := by
  haveI := A.euclidean_area.locallyFinite
  exact hf.1.continuous.memLp_of_hasCompactSupport hf.2

def lp (A : PlaneAtlas Ω) : tests A →ₗ[ℂ] Lp ℂ 2 A.area where
  toFun f := (lp_test f.property).toLp f.val
  map_add' f g := MemLp.toLp_add (lp_test f.property) (lp_test g.property)
  map_smul' c f := MemLp.toLp_const_smul c (lp_test f.property)

theorem inner_lp (h k : tests A) : inner ℂ (lp A h) (lp A k) = ∫ x, star (h.val x) * k.val x ∂A.area := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(lp_test h.property).coeFn_toLp,(lp_test k.property).coeFn_toLp] with x hx hy
  change inner ℂ ((lp_test h.property).toLp h.val x) ((lp_test k.property).toLp k.val x) = _
  rw [hx,hy]
  simp [mul_comm]

private theorem integral_real (v : ℂ) (hf : f ∈ tests A) :
    (∫ x, W A (v,0) f x ∂A.area) = 0 := by
  have h (L : ℂ →L[ℝ] ℝ) : L (∫ x, W A (v,0) f x ∂A.area) = 0 := by
    have hs : A.Smooth (L ∘ f) := fun x => L.contDiff.contDiffAt.comp _ (hf.1 x)
    have ht : tsupport (L ∘ f) ⊆ tsupport f := closure_mono fun _ hx he => hx (by simp [he])
    have he (x : Ω) : L (W A (v,0) f x) = A.diff (L ∘ f) x v := by
      change _ = fderiv ℝ (L ∘ (f ∘ (A.chart x).lift)) (A.proj x) v
      rw [(L.hasFDerivAt.comp _ (hf.1.smooth x).diff.hasFDerivAt).fderiv]
      simp [W,Dirichlet.W,Dirichlet.D]
    rw [← L.integral_comp_comm (integrable_test (test_W (v,0) hf))]
    simp_rw [he]
    exact integral_diff A v hs (hf.2.of_isClosed_subset (isClosed_tsupport _) ht)
  exact Complex.ext (h Complex.reCLM) (h Complex.imCLM)

theorem integral_W (v : ℂ × ℂ) (hf : f ∈ tests A) : (∫ x, W A v f x ∂A.area) = 0 := by
  have he (x : Ω) : W A v f x = W A (v.1,0) f x + Complex.I * W A (v.2,0) f x := by
    simp [W,Dirichlet.W,Dirichlet.D]
  simp_rw [he]
  rw [integral_add (integrable_test (test_W _ hf)) ((integrable_test (test_W _ hf)).const_mul _),
    integral_const_mul,integral_real _ hf,integral_real _ hf,mul_zero,add_zero]

end
end ZilberPink.RiemannCover
