import ZilberPink.AABGeneric
import ZilberPink.RealScaleIdentity

/-!
# Complex parameters for four-point transformations

For fixed source points, the denominators avoid finitely
many complex hyperplanes. Each numerator fiber giving
values in a fixed disk is convex and contains a constant
map. This makes analytic continuation possible on the
whole parameter set, including singular matrices.
-/

namespace ZilberPink.Legendre.HeckeNull

open Set Filter Coordinates
open scoped Topology
noncomputable section

abbrev Quad := Vec 4

def denom (M : Quad) (z : ℂ) := M 2 * z + M 3
def eval (M : Quad) (z : ℂ) := (M 0 * z + M 1) / denom M z
def det (M : Quad) := M 0 * M 3 - M 1 * M 2

def locus (V : Set ℂ) (x : Quad) : Set Quad :=
  {M | ∀ i, denom M (x i) ≠ 0 ∧ eval M (x i) ∈ V}

variable {V : Set ℂ} {x : Quad}

theorem denom_analytic (z : ℂ) (M : Quad) : AnalyticAt ℂ (fun T => denom T z) M := by
  have h := analyticAt_pi_iff.mp (analyticAt_id : AnalyticAt ℂ id M)
  exact ((h 2).mul analyticAt_const).add (h 3)

theorem eval_analytic (z : ℂ) {M : Quad} (hM : denom M z ≠ 0) : AnalyticAt ℂ (fun T => eval T z) M := by
  have h := analyticAt_pi_iff.mp (analyticAt_id : AnalyticAt ℂ id M)
  exact (((h 0).mul analyticAt_const).add (h 1)).div (denom_analytic z M) hM

theorem isOpen_locus (h : IsOpen V) (x : Quad) : IsOpen (locus V x) := by
  apply isOpen_iff_mem_nhds.mpr
  intro M hM
  exact eventually_all.mpr fun i => ((denom_analytic _ M).continuousAt.eventually_ne (hM i).1).and
    ((eval_analytic _ (hM i).1).continuousAt.eventually (h.mem_nhds (hM i).2))

private def anchor (v : ℂ) (M : Quad) : Quad := ![v*M 2,v*M 3,M 2,M 3]

private theorem anchor_mem {v : ℂ} (hv : v ∈ V) {M : Quad} (hM : ∀ i, denom M (x i) ≠ 0) :
    anchor v M ∈ locus V x := by
  intro i
  refine ⟨hM i,?_⟩
  change (v * M 2 * x i + v * M 3) / denom M (x i) ∈ V
  rw [mul_assoc,←mul_add,show M 2 * x i + M 3 = denom M (x i) from rfl,mul_div_cancel_right₀ _ (hM i)]
  exact hv

private theorem to_anchor (h : Convex ℝ V) {v : ℂ} (hv : v ∈ V) {M : Quad} (hM : M ∈ locus V x) :
    JoinedIn (locus V x) M (anchor v M) := by
  let f := fun t : ℝ => (1-t) • M + t • anchor v M
  have hc : Continuous f := by unfold f;fun_prop
  have hf : MapsTo f (Icc 0 1) (locus V x) := by
    intro t ht i
    have hd : denom (f t) (x i) = denom M (x i) := by
      unfold denom f
      simp only [Pi.add_apply,Pi.smul_apply,Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one,
        show anchor v M 2 = M 2 from rfl,show anchor v M 3 = M 3 from rfl]
      ring
    have he : eval (f t) (x i) = (1-t) • eval M (x i) + t • eval (anchor v M) (x i) := by
      unfold eval
      rw [hd,show denom (anchor v M) (x i) = denom M (x i) from rfl]
      simp only [f,Pi.add_apply,Pi.smul_apply,Complex.real_smul]
      ring
    rw [hd,he]
    exact ⟨(hM i).1,h (hM i).2 (anchor_mem hv (fun j => (hM j).1) i).2 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)⟩
  have hh := (((convex_Icc (0:ℝ) 1).isPathConnected ⟨0,by simp⟩).joinedIn 0 (by simp) 1 (by simp)).map_continuousOn hc.continuousOn
  simpa only [f,sub_zero,sub_self,one_smul,zero_smul,zero_add,add_zero] using hh.mono hf.image_subset

theorem preconnected_locus (h : Convex ℝ V) (hne : V.Nonempty) (x : Quad) : IsPreconnected (locus V x) := by
  obtain ⟨v,hv⟩ := hne
  let S := {M : Quad | ∀ i, denom M (x i) ≠ 0}
  let f := fun M : Quad => ∏ i, denom M (x i)
  have hf : AnalyticOnNhd ℂ f univ := fun M _ => Finset.analyticAt_fun_prod _ fun i _ => denom_analytic _ _
  have he : S = {M | f M ≠ 0} := by ext; simp [S,f,Finset.prod_ne_zero_iff]
  let M₀ : Quad := ![0,0,0,1]
  have h₀ : M₀ ∈ S := by simp [S,denom,M₀]
  have hs : IsPathConnected S := by
    rw [he] at h₀ ⊢
    have ho := isOpen_ne_fun (continuousOn_univ.mp hf.continuousOn) (continuous_const (y:=(0:ℂ)))
    simpa only [univ_inter] using PathCover.pathConnected_analytic_open isOpen_univ convex_univ hf ⟨M₀,mem_univ _,h₀⟩ ho (fun _ _ hz => hz)
  have ha : Continuous (anchor v) := by unfold anchor;fun_prop
  have hsub : anchor v '' S ⊆ locus V x := image_subset_iff.mpr fun _ hm => anchor_mem hv hm
  refine IsPathConnected.isConnected ?_ |>.isPreconnected
  refine ⟨anchor v M₀,anchor_mem hv h₀,fun M hm => ?_⟩
  have ht := (hs.joinedIn M₀ h₀ M (fun i => (hm i).1)).map_continuousOn ha.continuousOn
  exact (ht.mono hsub).trans (to_anchor h hv hm).symm

end
end ZilberPink.Legendre.HeckeNull
