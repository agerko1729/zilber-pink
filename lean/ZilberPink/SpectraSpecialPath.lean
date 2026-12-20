import ZilberPink.SeparatedSpectrumModel
import ZilberPink.IntegerCertificateOpen

/-!
# The same loop can be read at nearby equations, even if sites coalesce
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}

open FrameTuple FreeCoordinates
variable {h n q : ℕ} {p : Vec (h+r*r)} {C : Specialization.Chart p n}
    {w : Vec h → Space d l} {v : Vec h → Fin l → ℂ} {x : punctured P}

namespace Filtered

open ArithmeticKernel
local notation "k₀" => algebraicClosure ℚ ℂ
variable {a : Fin r → ℤ} {u : ℤ} {e : ℕ}

open BoundaryFamily RealizedFamily
variable {W : Slots d l → Ring h} {Q B : FamilyMatrix h r} {N : Mat r}
    {V : Variation (AffineLine.model P) r} {S : Set (Path x x)} {t : Vec n}

namespace IntegerCertificate
open ArithmeticDerivation.IntegerRelations

open ScottMotion ScottMotion.SeparatedSpectrum GaugeFamily ConjugateReturn
open scoped unitInterval

/-- The target set may contain extra sites and the denominator may
have multiple roots. -/
def Avoids (w : Space d l) (P : Finset ℂ) : Prop :=
  ∀ z ∉ P, (scalarPart w).eval z ≠ 0

theorem avoids_of_poles {w : Space d l} (h : scalarPart w = polePolynomial P) : Avoids w P := by
  intro z hz
  rw [h,eval_polePolynomial]
  exact (poles_ne_zero P z).mpr hz

def denom (W : Slots d l → Ring h) (p : Vec h × ℂ) := (scalarPart (basis W p.1)).eval p.2

private theorem analytic_basis (W : Slots d l → Ring h) (s : Vec h) : AnalyticAt ℂ (basis W) s := by
  apply analyticAt_pi_iff.mpr
  intro i
  change AnalyticAt ℂ (fun y => MvPolynomial.eval₂ _ y (W i)) _
  simp only [MvPolynomial.eval₂_eq_eval_map]
  exact AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp (show AnalyticAt ℂ id s from analyticAt_id)) _

theorem analytic_denom (W : Slots d l → Ring h) (s : Vec h) (z : ℂ) : AnalyticAt ℂ (denom W) (s,z) :=
  (analytic_poly (d:=d) (l:=l) Sum.inl (basis W s,z)).comp_of_eq
    (((analytic_basis W s).comp_of_eq analyticAt_fst rfl).prod analyticAt_snd) rfl

variable {s : Vec h}

theorem Avoids.analytic (hD : Avoids (basis W s) P) (γ : Path x x) : AnalyticAt ℂ (reading W γ) s := by
  have hh (z : ℂ) (hz : z ∉ P) : AnalyticAt ℂ (uncurry (coeff W)) (s,z) :=
    ((analytic_denom W s z).inv (hD _ hz)).fun_smul ((analytic_matrix (basis W s,z)).comp_of_eq
      (((analytic_basis W s).comp_of_eq analyticAt_fst rfl).prod analyticAt_snd) rfl)
  have hr := analytic_framedReturn (A:=uncurry (coeff W)) (L:=fun _ => 1) γ
    (fun t => hh _ (γ t).property) analyticAt_const (by simp)
  exact ((traceLinearMap (Fin r) ℂ ℂ).toContinuousLinearMap.analyticAt _).comp hr

theorem Avoids.near (hD : Avoids (basis W s) P) (γ : Path x x) :
    ∀ᶠ t in 𝓝 s, ∀ Q, scalarPart (basis W t) = polePolynomial Q →
      ∃ y : punctured Q, reading W γ t ∈ spectrumAt Q y.val (coeff W t) := by
  let g := fun v : I => (γ v).val
  have hg : Continuous g := continuous_subtype_val.comp γ.continuous
  have hu : ∀ᶠ t in 𝓝 s, ∀ z ∈ range g, denom W (t,z) ≠ 0 := by
    apply (isCompact_range hg).eventually_forall_of_forall_eventually
    rintro _ ⟨v,rfl⟩
    exact (analytic_denom W s _).continuousAt.eventually_ne (hD _ (γ v).property)
  filter_upwards [hu] with t ht Q hQ
  have hv (v) : g v ∉ Q := by
    have he := ht (g v) (mem_range_self v)
    rw [denom,hQ,eval_polePolynomial] at he
    exact (poles_ne_zero Q _).mp he
  let y : punctured Q := ⟨g 0,hv 0⟩
  have h₁ : g 1 = g 0 := congrArg Subtype.val (γ.target.trans γ.source.symm)
  let η : Path y y := ⟨⟨fun v => ⟨g v,hv v⟩,hg.subtype_mk _⟩,rfl,Subtype.ext h₁⟩
  have he : returnMatrix (coeff W t) η 1 = returnMatrix (coeff W t) γ 1 :=
    congrFun (framedReturn_eq_of_path (γ:=η) (η:=γ) (fun _ => rfl) (uncurry (coeff W)) (fun _ => 1)) t
  exact ⟨y,y,η,rfl,congrArg trace he⟩
end IntegerCertificate

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
