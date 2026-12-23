import ZilberPink.CharacterCriterion
import ZilberPink.DirichletFlux
import ZilberPink.DirichletTruncation

/-!
# Local convergence suffices for the distributional sign

Split a nonnegative compactly supported test into a finite
sum of nonnegative tests. Each is supported in a neighborhood
with one sequence of stationary energies.
-/

/-!
## Reciprocal sign from stationary compact truncations
-/

namespace ZilberPink.Energy.Dirichlet

open Filter Set MeasureTheory
open scoped Topology

theorem Family.stationaryAt_moving {r : ℕ} {t : ℂ} {K : Set ℂ} (P : Family r K t)
    {g : ℂ → ℂ → ℂ} {D : ℂ → ℂ → ℝ} (he : ∀ᶠ s in 𝓝 t, P.InCoordinates s (g s) (D s)) :
    StationaryAt (fun s => ∫ y in g s '' K, D s y) t :=
  ⟨r,K,P,(P.energy_moving he).symm⟩

end ZilberPink.Energy.Dirichlet

namespace ZilberPink.Energy.Characters

open Filter Set MeasureTheory
open scoped Topology

theorem reciprocalSign_of_stationary_limit {Ω : Type*} [TopologicalSpace Ω] {A : PlaneAtlas Ω} {e : Ω → ℝ}
    (he : A.Regular e) (hp : ∀ x, 0 < e x)
    (h : ∀ i, Dirichlet.StationaryLimit (A.chart i).domain (e ∘ (A.chart i).lift)) : ReciprocalSign A e := by
  intro i f hf hc hs hn
  obtain ⟨m,hm⟩ := (h i).laplacian (A.chart i).open_domain (he i)
    (he.continuous.comp (A.chart i).cont).measurable (fun _ _ => hp _)
  have hp' : 0 ≤ ∫ z, f z ∂m := integral_nonneg hn
  rw [hm.parts f hf hc hs] at hp'
  exact neg_nonneg.mp hp'

open PathCover Hermitian Cut Motion

variable {B : Type} [TopologicalSpace B] [LocPathConnectedSpace B]
    {P : Finset ℂ} {q r : ℕ} (D : Family B q) {π : B → punctured P} (hc : IsCoveringMap π)
    (H : D.Branches π) (b : (D.sheets ℤ).Total) (hb : Positive (D.X b.proj) r b.label)

include H hb in
theorem Family.sign_of_stationary_limit
    (h : ∀ i, Dirichlet.StationaryLimit ((D.atlas b π hc).chart i).domain
      (D.energy b r ∘ ((D.atlas b π hc).chart i).lift)) :
    ReciprocalSign (D.atlas b π hc) (D.energy b r) :=
  reciprocalSign_of_stationary_limit (D.regular_energy H b hb _ (fun _ => rfl)) (D.energy_pos b r hb) h

end ZilberPink.Energy.Characters

/-! ## From local limits to the sign condition -/

namespace ZilberPink.Energy.Dirichlet

open Function Set Filter MeasureTheory Metric
open scoped Topology ContDiff

noncomputable section

variable {U : Set ℂ} {e : ℂ → ℝ}

def LocalLimits (U : Set ℂ) (e : ℂ → ℝ) : Prop :=
  ∀ x ∈ U, ∃ V : Set ℂ, x ∈ V ∧ IsOpen V ∧ V ⊆ U ∧ StationaryLimit V e

private def test (e f : ℂ → ℝ) (z : ℂ) := fderiv ℝ f z (gradient (Weak.reciprocal ∘ e) z)

private theorem test_integrable {V : Set ℂ} (hv : IsOpen V) {ν : Measure ℂ}
    (hν : Weak.Laplacian V (Weak.reciprocal ∘ e) ν) {f : ℂ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (ht : tsupport f ⊆ V) : Integrable (test e f) := by
  have hi : IntegrableOn (test e f) (tsupport f) :=
    Weak.integrable_pair hv hc ht hν.measurable (hν.integrable _ hc ht)
      ((hf.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).locallyLipschitz.locallyLipschitzOn)
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp hi
  intro z hz
  by_contra hn
  exact hz (by rw [test,fderiv_of_notMem_tsupport ℝ hn,ContinuousLinearMap.zero_apply])

theorem sign_of_local_laplacian
    (h : ∀ x ∈ U, ∃ V : Set ℂ, x ∈ V ∧ IsOpen V ∧ ∃ ν, Weak.Laplacian V (Weak.reciprocal ∘ e) ν)
    {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (ht : tsupport f ⊆ U) (hn : ∀ z, 0 ≤ f z) :
    (∫ z, fderiv ℝ f z (gradient (Weak.reciprocal ∘ e) z)) ≤ 0 := by
  classical
  have hd (x : U) : ∃ b : ContDiffBump x.val, ∃ V : Set ℂ, tsupport b ⊆ V ∧ IsOpen V ∧
      ∃ ν, Weak.Laplacian V (Weak.reciprocal ∘ e) ν := by
    obtain ⟨V,hx,hv,hs⟩ := h x.val x.2
    obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp (hv.mem_nhds hx)
    let b : ContDiffBump x.val := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
    exact ⟨b,V,b.tsupport_eq ▸ hb,hv,hs⟩
  choose b V hb hv ν hν using hd
  let S (x : U) := interior {y | b x y = 1}
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover S (fun _ => isOpen_interior)
    (fun x hx => mem_iUnion_of_mem (⟨x,ht hx⟩ : U) (mem_interior_iff_mem_nhds.mpr (b ⟨x,ht hx⟩).eventuallyEq_one))
  suffices ∀ f : ℂ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∀ z, 0 ≤ f z) → (tsupport f ⊆ ⋃ i ∈ s, S i) → Integrable (test e f) ∧ (∫ z, test e f z) ≤ 0 by
    exact (this f hf hc hn hs).2
  clear hs
  induction s using Finset.induction with
  | empty =>
    intro f _ _ _ ht
    have hh : tsupport f = ∅ := by simpa using ht
    have hz : test e f = 0 := funext fun z => by simp [test,fderiv_of_notMem_tsupport ℝ (show z ∉ tsupport f by simp [hh])]
    rw [hz]
    exact ⟨integrable_zero _ _ _,by simp⟩
  | @insert i s _ ih =>
    intro f hf hc hn hs
    let g := fun z => f z * b i z
    let k := fun z => f z * (1 - b i z)
    have hg : ContDiff ℝ ∞ g := hf.mul (b i).contDiff
    have hk : ContDiff ℝ ∞ k := hf.mul (contDiff_const.sub (b i).contDiff)
    have hcg : HasCompactSupport g := hc.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_left
    have hck : HasCompactSupport k := hc.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_left
    have ht : tsupport g ⊆ V i := tsupport_mul_subset_right.trans (hb i)
    have hk' : tsupport k ⊆ ⋃ j ∈ s, S j := by
      intro z hz
      obtain ⟨j,hj,hw⟩ := mem_iUnion₂.mp (hs (tsupport_mul_subset_left hz))
      rcases Finset.mem_insert.mp hj with heq | hj
      · subst j
        have hu : k =ᶠ[𝓝 z] 0 := by
          filter_upwards [mem_interior_iff_mem_nhds.mp hw] with x hx
          change b _ x = 1 at hx
          simp [k,hx]
        exact (notMem_tsupport_iff_eventuallyEq.mpr hu hz).elim
      exact mem_iUnion₂_of_mem hj hw
    obtain ⟨hi,hl⟩ := ih k hk hck (fun z => mul_nonneg (hn z) (sub_nonneg.mpr (b i).le_one)) hk'
    have hi' := test_integrable (hv i) (hν i) hg hcg ht
    have hn' : 0 ≤ ∫ z, g z ∂ν i := integral_nonneg fun z => mul_nonneg (hn z) (b i).nonneg
    rw [(hν i).parts g hg hcg ht] at hn'
    have hadd : test e f = test e g + test e k := by
      have hh : f = g + k := funext fun z => by simp only [Pi.add_apply,g,k]; ring
      funext z
      rw [hh,test,fderiv_add (hg.differentiable (by simp) z) (hk.differentiable (by simp) z)]
      rfl
    rw [hadd]
    refine ⟨hi'.add hi,?_⟩
    simp only [Pi.add_apply,integral_add hi' hi]
    exact add_nonpos (neg_nonneg.mp hn') hl

theorem LocalLimits.sign (h : LocalLimits U e) (he : LocallyLipschitzOn U e) (hm : Measurable e)
    (hp : ∀ z ∈ U, 0 < e z) {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (ht : tsupport f ⊆ U) (hn : ∀ z, 0 ≤ f z) :
    (∫ z, fderiv ℝ f z (gradient (Weak.reciprocal ∘ e) z)) ≤ 0 := by
  refine sign_of_local_laplacian ?_ hf hc ht hn
  intro x hx
  obtain ⟨V,hx,hv,hvu,hs⟩ := h x hx
  exact ⟨V,hx,hv,hs.laplacian hv (he.mono hvu) hm fun y hy => hp y (hvu hy)⟩

end
end ZilberPink.Energy.Dirichlet

namespace ZilberPink.Energy.Characters

open Function Set MeasureTheory

theorem reciprocalSign_of_local_limits {Ω : Type*} [TopologicalSpace Ω] {A : PlaneAtlas Ω} {e : Ω → ℝ}
    (he : A.Regular e) (hp : ∀ x, 0 < e x)
    (h : ∀ i, Dirichlet.LocalLimits (A.chart i).domain (e ∘ (A.chart i).lift)) : ReciprocalSign A e :=
  fun i _ hf hc ht hn => (h i).sign (he i) (he.continuous.comp (A.chart i).cont).measurable (fun _ _ => hp _) hf hc ht hn

open PathCover Hermitian Cut Motion

variable {B : Type} [TopologicalSpace B] [LocPathConnectedSpace B]
    {P : Finset ℂ} {q r : ℕ} (D : Family B q) {π : B → punctured P} (hc : IsCoveringMap π)
    (H : D.Branches π) (b : (D.sheets ℤ).Total) (hb : Positive (D.X b.proj) r b.label)

include H hb in
theorem Family.sign_of_local_limits
    (h : ∀ i, Dirichlet.LocalLimits ((D.atlas b π hc).chart i).domain
      (D.energy b r ∘ ((D.atlas b π hc).chart i).lift)) :
    ReciprocalSign (D.atlas b π hc) (D.energy b r) :=
  reciprocalSign_of_local_limits (D.regular_energy H b hb _ (fun _ => rfl)) (D.energy_pos b r hb) h

end ZilberPink.Energy.Characters
