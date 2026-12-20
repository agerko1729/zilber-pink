import ZilberPink.CoefficientMotionDerivative
import ZilberPink.ArithmeticRetractHorizontal
import ZilberPink.HiggsScalarMatrix

/-!
# Arithmetic rational one-forms on an affine locus
-/

namespace ZilberPink.Fuchsian.Infinitesimal.TraceEvidence

open Filter Function Set Metric PathCover Coordinates Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {r : ℕ} {P : Finset ℂ} {A B F U : ℂ → Mat r}

open MvPolynomial
local notation "k₀" => algebraicClosure ℚ ℂ

abbrev Poly (d : ℕ) := MvPolynomial (Fin d) k₀

variable {d : ℕ} (δ : ArithmeticDerivation) {x : Vec d}

def ev (p : Poly d) (x : Vec d) := eval x (MvPolynomial.map (algebraMap k₀ ℂ) p)

theorem ev_diff (p : Poly d) : DifferentiableAt ℂ (ev p) x :=
  (AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) _).differentiableAt

theorem ev_drift (p : Poly d) : fderiv ℂ (ev p) x (δ ∘ x) = δ (ev p x) :=
  ArithmeticDerivation.polynomial_differential x δ p

def RationalAt (f : Vec d → ℂ) (x : Vec d) : Prop :=
  ∃ p q : Poly d, ev q x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, f y = ev p y / ev q y

theorem RationalAt.derivative {f : Vec d → ℂ} (h : RationalAt f x) :
    fderiv ℂ f x (δ ∘ x) = δ (f x) := by
  obtain ⟨p,q,hn,he⟩ := h
  let g := fun t : ℂ => x + t • (δ ∘ x)
  have hg : HasDerivAt g (δ ∘ x) 0 := by
    simpa [g] using ((hasDerivAt_id' (0:ℂ)).smul_const (δ ∘ x)).const_add x
  have hz : g 0 = x := by simp [g]
  have hr (k : Poly d) : HasDerivAt (ev k ∘ g) (δ (ev k x)) 0 := by
    rw [←ev_drift]
    exact (ev_diff k).hasFDerivAt.comp_hasDerivAt_of_eq _ hg hz.symm
  let e := fun y => ev p y / ev q y
  change f =ᶠ[𝓝 x] e at he
  rw [he.fderiv_eq,he.self_of_nhds]
  have hv' (k : Poly d) : AnalyticAt ℂ (ev k) x := AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) _
  have hd : DifferentiableAt ℂ e x := ((hv' p).div (hv' q) hn).differentiableAt
  have hv := hd.hasFDerivAt.comp_hasDerivAt_of_eq _ hg hz.symm
  have ht := hv.unique ((hr p).fun_div (hr q) (by simpa [hz] using hn))
  simp only [Function.comp_apply,hz,e,δ.leibniz_div,smul_eq_mul] at ht ⊢
  rw [ht]
  ring

/-- The tangent space cut out by all arithmetic equations on the given locus. -/
def tangent (W : Set (Vec d)) (x : Vec d) : Submodule ℂ (Vec d) :=
  ⨅ p : Poly d, ⨅ (_ : ∀ y ∈ W, ev p y = 0), (fderiv ℂ (ev p) x).ker

theorem tangent_delta {W : Set (Vec d)} (hx : x ∈ W) : δ ∘ x ∈ tangent W x := by
  simp only [tangent,Submodule.mem_iInf,LinearMap.mem_ker]
  intro p h
  change fderiv ℂ (ev p) x (δ ∘ x) = 0
  rw [ev_drift,h x hx,map_zero]

theorem tangent_deriv {W : Set (Vec d)} {g : ℂ → Vec d} {t : ℂ}
    (hg : DifferentiableAt ℂ g t) (hw : ∀ᶠ z in 𝓝 t, g z ∈ W) :
    deriv g t ∈ tangent W (g t) := by
  simp only [tangent,Submodule.mem_iInf,LinearMap.mem_ker]
  intro p h
  have he : ev p ∘ g =ᶠ[𝓝 t] fun _ => 0 := hw.mono fun z hz => h _ hz
  exact ((ev_diff p).hasFDerivAt.comp_hasDerivAt t hg.hasDerivAt).unique
    ((hasDerivAt_const t (0:ℂ)).congr_of_eventuallyEq he)

end
end ZilberPink.Fuchsian.Infinitesimal.TraceEvidence
