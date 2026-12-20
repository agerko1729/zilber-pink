import ZilberPink.BKUFieldTransport
import ZilberPink.BKUFieldCone
import ZilberPink.BKUFieldConjugate

/-!
# Infinitesimal reality forces horizontal arithmetic tangents
-/

namespace ZilberPink.Coordinates.FieldTransport

open Function Set Filter
open scoped Topology
noncomputable section

open Specialization Matrix
variable {m n d r : ℕ}

variable {w : Vec n} {A : Vec d → Mat r} {u : Vec r} {C : Chart w d}
    {p : Vec m → Vec d}

/-- A parameter and the *same* conjugate of the base and column. -/
def Coherent (C : Chart w d) (A : Vec d → Mat r) (u : Vec r) (z : Vec d × Vec (n+r)) : Prop :=
  C.g z.1 = z.2 ∘ Fin.castAdd r ∧ ∃ σ : ArithmeticAut, z.2 = σ ∘ origin w A u

def back (A : Vec d → Mat r) (z : Vec d × Vec (n+r)) : Vec r :=
  (A z.1)⁻¹.mulVec (z.2 ∘ Fin.natAdd n)

/-- Imaginary part in the flat frame, relative to the distance
moved by the entire arithmetic tuple. -/
def FirstOrderReal (C : Chart w d) (A : Vec d → Mat r) (u : Vec r) : Prop :=
  ∀ (j : Fin r) (ε : ℝ), 0 < ε → ∀ᶠ z in 𝓝 ((0 : Vec d),origin w A u), Coherent C A u z →
    |(back A z j).im| ≤ ε * dist z.2 (origin w A u)

def Parallel (C : Chart w d) (A : Vec d → Mat r) (u : Vec r) : Prop :=
  ∀ᶠ z in 𝓝 ((0 : Vec d),origin w A u), Coherent C A u z → back A z = u

theorem Parallel.firstOrderReal (h : Parallel C A u) (hu : star u = u) : FirstOrderReal C A u := by
  intro j ε hε
  have hz : (u j).im = 0 := by
    have he := congrArg Complex.im (congrFun hu j)
    change -(u j).im = (u j).im at he
    linarith
  filter_upwards [h] with z he hz'
  rw [he hz',hz,abs_zero]
  exact mul_nonneg hε.le dist_nonneg

variable (ha : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0) (hi : (A 0).det ≠ 0)
    (hu : star u = u)

include ha hi hu in
theorem FirstOrderReal.zero_speed (h : FirstOrderReal C A u) (F : Chart (origin w A u) m)
    (hp : AnalyticAt ℂ p 0) (h₀ : p 0 = 0)
    (he : C.g ∘ p =ᶠ[𝓝 0] fun t => F.g t ∘ Fin.castAdd r) :
    fderiv ℂ (flat F p) 0 = 0 := by
  by_contra hn
  have hf := analytic_flat F ha hi hp h₀
  have hr : star (flat F p 0) = flat F p 0 := by rwa [flat_center F h₀ hi]
  obtain ⟨j,ε,hε,hf'⟩ := FieldCone.frequently_im_dist hf hr hn F.analytic
  let E := fun t => ε * dist (F.g t) (F.g 0) < |(flat F p t j).im|
  have ho : ∀ᶠ t in 𝓝 0, E t → ∀ᶠ s in 𝓝 t, E s := by
    filter_upwards [F.analytic.eventually_analyticAt,hf.eventually_analyticAt] with t ht hs hE
    have h₁ : ContinuousAt (fun s => ε * dist (F.g s) (F.g 0)) t :=
      continuousAt_const.mul (ht.continuousAt.dist continuousAt_const)
    have h₂ : ContinuousAt (fun s => |(flat F p s j).im|) t :=
      (Complex.continuous_im.continuousAt.comp (analyticAt_pi_iff.mp hs j).continuousAt).abs
    exact h₁.eventually_lt h₂ hE
  have ht : Tendsto (fun t => (p t, F.g t)) (𝓝 0) (𝓝 (0,origin w A u)) := by
    simpa only [h₀,F.center] using (hp.continuousAt.prodMk F.analytic.continuousAt).tendsto
  obtain ⟨t,⟨hlt,hσ⟩,he',hh⟩ := ((F.frequently_conjugate ho hf').and_eventually
    (he.and (ht.eventually (h j ε hε)))).exists
  change ε * dist (F.g t) (F.g 0) < |(back A (p t,F.g t) j).im| at hlt
  rw [F.center] at hlt
  exact hlt.not_ge (hh ⟨he',hσ⟩)

include ha hi hu in
theorem FirstOrderReal.horizontal (h : FirstOrderReal C A u) (v : Vec d) :
    fderiv ℂ (tuple C A u) 0 v ∈ relationTangent (origin w A u) := by
  obtain ⟨k,⟨F⟩⟩ := exists_chart (origin w A u)
  obtain ⟨p,hp,h₀,he,hs⟩ := F.exists_append_projection C
  obtain ⟨b,rfl⟩ := hs v
  rw [horizontal_speed F ha hi hp h₀ he b (by rw [h.zero_speed ha hi hu F hp h₀ he];rfl),
    ←F.tangent_range]
  exact ⟨b,rfl⟩

end
end ZilberPink.Coordinates.FieldTransport
