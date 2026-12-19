import ZilberPink.MomentFactors
import ZilberPink.QuotientMoments
import ZilberPink.QuotientModelGerm

/-!
# Local invariant coordinates of a polarized quotient

A finite list of mixed moments of normalized representatives
separates nearby classes. At each such class, every relative
holomorphic function is the restriction of an ambient germ
in those same coordinates.
-/

namespace ZilberPink.Coordinates.PolarizedQuotient

open Set Filter ComplexGerms MomentAlgebra
open scoped Topology Matrix.Norms.Elementwise

variable {r d k : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} {C : polarizedFrames w a Q}

structure MomentChart (x : PolarizedQuotient w a Q Γ) (k : ℕ) where
  coord : PolarizedQuotient w a Q Γ → Vec k
  region : Set (PolarizedQuotient w a Q Γ)
  isOpen : IsOpen region
  mem : x ∈ region
  holomorphic : ∀ y ∈ region, FrameHolomorphic univ y coord
  continuous : ∀ y ∈ region, ContinuousAt coord y
  injective : InjOn coord region
  factors : ∀ y ∈ region, ∀ (A : Set (PolarizedQuotient w a Q Γ)) (v : PolarizedQuotient w a Q Γ → ℂ),
    FrameHolomorphic A y v → ∃ f : Vec k → ℂ, AnalyticAt ℂ f (coord y) ∧
      ∀ᶠ z in 𝓝 y, z ∈ A → f (coord z) = v z

variable (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
    (hI : ∀ e ∈ Γ, e.integral)

include hQ in
private theorem factor_cluster (R : Representatives C Γ) [Fintype (flagStabilizer Γ C)]
    (l : Mat r ≃L[ℂ] Vec d) {B : polarizedFrames w a Q} (hB : B ∈ R.region)
    {p : PolarizedQuotient w a Q Γ → Vec k} (hp : ContinuousAt p (mk Γ B))
    (hm : Moments (fun e (D : polarizedFrames w a Q) => l (R.lift e D.val)) (factors (p ∘ mk Γ) B))
    {A : Set (PolarizedQuotient w a Q Γ)} {v : PolarizedQuotient w a Q Γ → ℂ}
    (hv : FrameHolomorphic A (mk Γ B) v) :
    ∃ f : Vec k → ℂ, AnalyticAt ℂ f (p (mk Γ B)) ∧ ∀ᶠ y in 𝓝 (mk Γ B), y ∈ A → f (p y) = v y := by
  let X := fun e (D : polarizedFrames w a Q) => l (R.lift e D.val)
  have hX (e) : ContinuousAt (X e) B := l.continuous.continuousAt.comp
    ((R.analytic e B hB).continuousAt.comp continuous_subtype_val.continuousAt)
  have ho := isOpenQuotientMap (w := w) (a := a) Γ hQ
  obtain ⟨T, he, hT⟩ := R.same 1 B hB
  have h₀ : l.symm (X 1 B) = T.val := (l.symm_apply_apply _).trans he.symm
  rw [← hT] at hv
  obtain ⟨f, hf, heq⟩ := (frameHolomorphic_iff hQ T).mp hv
  rw [nhds_subtype] at heq
  obtain ⟨U, hU, hu⟩ := mem_comap.mp heq
  have hh (e) (he : X e B = X 1 B) :
      ∀ᶠ D in 𝓝 B, D ∈ mk Γ ⁻¹' A → (f ∘ l.symm) (X e D) = (v ∘ mk Γ) D := by
    have ht : Tendsto (l.symm ∘ X e) (𝓝 B) (𝓝 T.val) := by
      rw [← h₀, ← he]
      exact (l.symm.continuous.continuousAt.comp (hX e)).tendsto
    filter_upwards [R.isOpen.mem_nhds hB, ht.eventually hU] with D hd ht hm
    obtain ⟨E, he, hE⟩ := R.same e D hd
    have heq : l.symm (X e D) = E.val := (l.symm_apply_apply _).trans he.symm
    change l.symm (X e D) ∈ U at ht
    change f (l.symm (X e D)) = v (mk Γ D)
    rw [heq, ← hE]
    exact hu (a := E) (show E.val ∈ U from heq ▸ ht) (hE.symm ▸ hm)
  obtain ⟨g, hg, heg⟩ := exists_factor_of_common_value hm (hp.comp ho.continuous.continuousAt) hX 1
    (hf.comp_of_eq (l.symm.analyticAt _) h₀) hh
  refine ⟨g, hg, ?_⟩
  filter_upwards [ho.isOpenMap.image_mem_nhds heg] with y hy hm
  obtain ⟨D, hD, rfl⟩ := hy
  exact hD hm

include hQ hI in
theorem exists_momentChart (x : PolarizedQuotient w a Q Γ) : ∃ k, Nonempty (MomentChart x k) := by
  classical
  obtain ⟨C, rfl⟩ := Quotient.exists_rep x
  let K := flagStabilizer Γ C
  haveI : Finite K := finite_flagStabilizer hQ hI C
  letI := Fintype.ofFinite K
  obtain ⟨R⟩ := exists_representatives C hQ hI
  let l := (Module.finBasis ℂ (Mat r)).equivFun.toContinuousLinearEquiv
  let n := Module.finrank ℂ (Mat r)
  let J := Fin n → Fin (Fintype.card K + 1)
  let k := Module.finrank ℂ (J → ℂ)
  let L := (Module.finBasis ℂ (J → ℂ)).equivFun.toContinuousLinearEquiv
  let P := fun B (b : J) => ∏ j, l B j ^ (b j).val
  have hP (B) : AnalyticAt ℂ P B := analyticAt_pi_iff.mpr fun b =>
    Finset.analyticAt_fun_prod _ fun j _ => (analyticAt_pi_iff.mp (l.analyticAt _) j).pow _
  obtain ⟨v, _, he⟩ := R.analytic_sum (hP C.val)
  let p := L ∘ v
  let W := mk Γ '' R.region
  have ho : IsOpen W := (isOpenQuotientMap Γ hQ).isOpenMap _ R.isOpen
  have hhol : ∀ y ∈ W, FrameHolomorphic univ y p := by
    rintro _ ⟨B, hB, rfl⟩
    let F := fun D => ∑ e, P (R.lift e D)
    have hf : AnalyticAt ℂ F B.val :=
      Finset.analyticAt_fun_sum _ fun e _ => (hP _).comp (R.analytic e B hB)
    refine ⟨B, rfl, L ∘ F, (L.analyticAt _).comp hf, ?_⟩
    filter_upwards [R.isOpen.mem_nhds hB] with D hd _
    exact congrArg L (he D hd).symm
  have hc (y) (hy : y ∈ W) : ContinuousAt p y :=
    ((hhol y hy).continuousWithinAt hQ (mem_univ _)).continuousAt univ_mem
  have hv (B) (hB : B ∈ R.region) (b : J) :
      L.symm (p (mk Γ B)) b = ∑ e, ∏ j, l (R.lift e B.val) j ^ (b j).val := by
    simp only [p, Function.comp_apply, L.symm_apply_apply, he B hB, Finset.sum_apply, P]
  refine ⟨k, ⟨p, W, ho, ⟨C, R.mem, rfl⟩, hhol, hc, ?_, ?_⟩⟩
  · rintro _ ⟨B, hb, rfl⟩ _ ⟨D, hd, rfl⟩ he
    have hm (b : J) : (∑ e, ∏ j, l (R.lift e B.val) j ^ (b j).val) =
        ∑ e, ∏ j, l (R.lift e D.val) j ^ (b j).val := by rw [← hv B hb, ← hv D hd, he]
    obtain ⟨e, he⟩ := exists_eq_of_moments (X := fun e T => l (R.lift e T))
      (u := B.val) (v := D.val) hm 1
    obtain ⟨B', hb', hbq⟩ := R.same 1 B hb
    obtain ⟨D', hd', hdq⟩ := R.same e D hd
    have h : D' = B' := Subtype.ext (hd'.trans ((l.injective he).trans hb'.symm))
    exact hbq.symm.trans (h ▸ hdq)
  · rintro _ ⟨B, hB, rfl⟩ A g hg
    refine factor_cluster hQ R l hB (hc _ ⟨B, hB, rfl⟩) ?_ hg
    intro b
    refine ⟨fun u => L.symm u b, analyticAt_pi_iff.mp (L.symm.analyticAt _) b, ?_⟩
    filter_upwards [R.isOpen.mem_nhds hB] with D hD
    exact hv D hD b

end ZilberPink.Coordinates.PolarizedQuotient
