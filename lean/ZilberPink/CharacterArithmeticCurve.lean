import ZilberPink.ParameterPair
import ZilberPink.ParameterRadius
import ZilberPink.ParameterRootHeight
import ZilberPink.CharacterIndex
import ZilberPink.CharacterUnmarkedHeight
import ZilberPink.DirichletLocalSign

/-!
# The fixed-character test on a curve with bounded plane equations
-/

/-!
## The marked parameter configuration from individual height bounds
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Cut
namespace Equation

def parameterHeight (d h : ℕ) := (max h (pairCost d h):ℕ) * Real.log 2

variable {d h : ℕ} {P : Finset ℂ} {w : punctured P}

theorem marked_parameter (hn : P.Nonempty) (hs : ∀ z ∈ insert w.val P, Clearing d h z) :
    PuncturedLine (puncturedCover P w) P (PathCover.point w) (parameterHeight d h) := by
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  have ht : 0 ≤ parameterHeight d h := by unfold parameterHeight; positivity
  have he : Real.exp (parameterHeight d h) = (2:ℝ)^(max h (pairCost d h)) := by
    rw [parameterHeight,Real.exp_nat_mul,Real.exp_log (by norm_num)]
  refine punctured_line P w hn ht ?_ ?_
  · rw [he]
    exact fun z hz => (hs z hz).size.trans (pow_le_pow_right₀ (by norm_num) (le_max_left _ _))
  rw [Real.exp_neg,he]
  intro z hz u hu hne
  refine le_trans ?_ ((hs z hz).gap (hs u hu) hne)
  rw [inv_pow]
  gcongr
  · norm_num
  exact le_max_right _ _

end Equation

end
end ZilberPink.Energy.Characters

/-! ## Applying the fixed-character test -/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Equation
namespace Configuration
variable {B : Type} [TopologicalSpace B] [LocPathConnectedSpace B] [PathConnectedSpace B] [T2Space B]
    {P : Finset ℂ} {π : B → punctured P} (hc : IsCoveringMap π)
    {q : ℕ} {S : B → Finset ℂ} (h : Configuration π q S)

/-- The test after restriction to a curve on which the reduced trace is fixed.
All parameter coordinates and deleted values may be tested individually. -/
theorem fixed_of_estimates (hn : P.Nonempty) (hq : 0 < q) (r m s k v : ℕ) (A K : ℝ)
    (hA : 0 ≤ A) (hm : UniformAt K m) :
    let D := h.family hc.continuous
    ∀ b : (D.sheets ℤ).Total, Positive (D.X b.proj) r b.label → TraceOver (D.X b.proj) r b.label →
      (π ⁻¹' {π b.proj}).Finite → D.stabilizer (D.reduced m b) = ⊤ →
      (∀ x, DataAt P s A (π x) (S x)) → (∀ z ∈ insert (π b.proj).val P, Clearing k v z) →
      (∀ i, Dirichlet.LocalLimits ((D.atlas b π hc).chart i).domain
        (D.energy b r ∘ ((D.atlas b π hc).chart i).lift)) →
      heightCost P.card s (parameterHeight k v) A + q ≤ K →
      Characters.Bounds r q P.card (π ⁻¹' {π b.proj}).ncard (parameterHeight k v) (D.energy b r (D.start b)) K →
      D.stabilizer b = ⊤ := by
  intro D b hb hr hp hf he hs hl hK hB
  let H := h.holomorphic hc.continuous hq
  have W := marked_parameter hn hs
  have hd := D.degree_of_fixed (D.reduced m b) π hf
  have hG := D.sign_of_local_limits hc H b hb hl
  have hQ := h.height hc.continuous b W hq hA hK he
  obtain ⟨_,_,hg⟩ := hm B P q r _ D π hc b _ W ⟨H⟩ hb hr hp hG hd.le hB hQ
  exact (D.stabilizer_eq m b hg.1).trans hf

end Configuration

end
end ZilberPink.Energy.Characters
