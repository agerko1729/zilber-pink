import ZilberPink.LegendreLine

/-!
# Paths crossing the real axis once, away from three punctures
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}

open AffineLine
open scoped unitInterval

theorem real_of_triple {z : ℂ} (h : z ∈ triple) : z.im = 0 := by
  simp only [triple,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl <;> norm_num

def above : Space triple := of (1+Complex.I) (fun h => by
  have he := real_of_triple h
  norm_num at he)

def below : Space triple := of (1-Complex.I) (fun h => by
  have he := real_of_triple h
  norm_num at he)

def curve (d t : ℝ) : ℂ :=
  ((d + (1-d)*(1-2*t)^2 : ℝ):ℂ) + ((1-2*t : ℝ):ℂ)*Complex.I

theorem curve_real {d t : ℝ} (h : (curve d t).im = 0) : curve d t = d := by
  have h' : 1-2*t = 0 := by
    simpa only [curve,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,zero_add] using h
  simp [curve,h']

def Place := {d : ℝ // (d:ℂ) ∉ triple}

def site (d : Place) : Space triple := of d.1 d.2

def crosses (d : Place) : Path ((model triple).point above) ((model triple).point below) where
  toFun t := classicalLine triple ⟨curve d.1 t,
    fun h => d.2 ((curve_real (real_of_triple h)) ▸ h)⟩
  continuous_toFun := by
    apply (classicalLine triple).continuous.comp
    apply Continuous.subtype_mk
    unfold curve
    fun_prop
  source' := by
    apply congrArg (model triple).point
    apply coord_injective
    change curve d.1 0 = 1+Complex.I
    simp [curve]
  target' := by
    apply congrArg (model triple).point
    apply coord_injective
    change curve d.1 1 = 1-Complex.I
    norm_num [curve,sub_eq_add_neg]

theorem crosses_patch (d : Place) (c : ℂ) (h₀ : c ∈ triple) (h₁ : c+1 ∈ triple) (t : I) :
    (model triple).value (crosses d t) ∈ (shifted triple c h₀ h₁).charts.patch (site d) := by
  change curve d.1 t - c ∈ (Patch.pick ((d.1:ℂ) - c)).region
  by_cases h : (curve d.1 t).im = 0
  · rw [curve_real h]
    exact (shifted triple c h₀ h₁).charts.covers (site d)
  apply Patch.nonreal
  simpa only [Complex.sub_im,real_of_triple h₀,sub_zero] using h
end
end ZilberPink.Legendre
