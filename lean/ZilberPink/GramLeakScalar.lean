import ZilberPink.GramLeakModes
import ZilberPink.CauchyJetPatch

namespace ZilberPink.GramLeak

open Set Function Filter
open scoped Topology
noncomputable section

open Matrix FrameTaylor CauchyJet
open OrbitDescent.Jet (coeff)
open scoped Kronecker
variable {I : Type} [DecidableEq I] {d l : ℕ}

def coefficients (f : ℂ → ℂ) (l : ℕ) : Matrix (Fin l) (Fin l) ℂ :=
  fun i j => if j ≤ i then coeff f (i.val-j.val) else 0

def mult (I : Type) [DecidableEq I] (f : ℂ → ℂ) (l : ℕ) := onModes I (coefficients f l)

def translation (p q : ℂ) (d l : ℕ) : Matrix (Fin l) (Fin d) ℂ :=
  fun i j => (j.val.choose i.val : ℂ)*(q-p)^(j.val-i.val)

theorem shift_modes (p q : ℂ) (d l : ℕ) : shift I p q d l = onModes I (translation p q d l) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp [shift,onModes,translation,Matrix.one_apply]

theorem mult_series (f : ℂ → ℂ) (l : ℕ) :
    mult I f l = series (fun k i j => coeff (fun t => f t * (1 : Matrix I I ℂ) i j) k) l := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp only [mult,onModes,coefficients,kronecker_apply,series]
  split
  · unfold coeff
    rw [iteratedDeriv_mul_const_field,mul_div_right_comm]
  · rw [zero_mul]

variable [Fintype I]

theorem mult_read {f : ℂ → ℂ} {u : ℂ → I → ℂ} (hf : AnalyticAt ℂ f 0)
    (hu : ∀ i, AnalyticAt ℂ (fun t => u t i) 0) (l : ℕ) :
    (mult I f l).mulVec (read l u) = read l (fun t => f t • u t) := by
  let A : ℂ → Matrix I I ℂ := fun t => f t • 1
  have ha (i j) : AnalyticAt ℂ (fun t => A t i j) 0 := hf.mul analyticAt_const
  rw [mult_series]
  refine (series_read A u ha hu l).trans ?_
  simp only [A,smul_mulVec,one_mulVec]

theorem mult_cancel {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (he : ∀ᶠ z in 𝓝 0, f z * g z = 1) (l : ℕ) :
    mult I f l * mult I g l = 1 := by
  apply ext_iff_mulVec.mpr
  intro v
  rw [← mulVec_mulVec,one_mulVec,← read_polynomial v,mult_read hg (polynomial_at _ _),
    mult_read (u := fun t => g t • polynomial v t) hf (fun i => hg.mul (polynomial_at v 0 i))]
  refine read_congr ?_
  filter_upwards [he] with z hz
  rw [smul_smul,hz,one_smul]

end
end ZilberPink.GramLeak
