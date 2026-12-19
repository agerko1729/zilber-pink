import ZilberPink.AffineMarkers
import ZilberPink.TranslatedInverse
import ZilberPink.LegendreShiftNorm

/-!
# Continuous injective modular coordinates and a closed graph
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace AffinePrincipal

open PrimeChart MvPolynomial
variable {d : ℕ} (p : Pol d)

namespace Markers

open Legendre

abbrev Tuple (d : ℕ) := Index d → ℂ

def values (v : region (cut p)) (a : Index d) : ℂ := jInvariant (eval v.val (marker p a))

theorem continuous_values : Continuous (values p) := by
  refine continuous_pi fun a => continuous_iff_continuousAt.mpr fun v => ?_
  have h := (mem_cut p v.val).mp v.2 a
  exact (Translates.diff h.1 h.2).1.continuousAt.comp_of_eq
    ((marker p a).continuous_eval.comp continuous_subtype_val).continuousAt rfl

theorem injective_values : Injective (values p) := by
  intro v w h
  apply Subtype.ext
  funext i
  refine Translates.injective (good p v i) (good p w i) (fun j => ?_)
  simpa only [values,marker_some] using congrFun h (some (i,j))

def graph : Set (Vec d × Tuple d) :=
  {v | ∀ a, let x := eval v.1 (marker p a)
    256 * (1-x+x^2)^3 = v.2 a * (x^2*(1-x)^2)}

theorem closed_graph : IsClosed (graph p) := by
  rw [graph,setOf_forall]
  refine isClosed_iInter fun a => ?_
  have h : Continuous (fun v : Vec d × Tuple d => eval v.1 (marker p a)) :=
    (marker p a).continuous_eval.comp continuous_fst
  exact isClosed_eq (continuous_const.mul (((continuous_const.sub h).add (h.pow 2)).pow 3))
    (((continuous_apply a).comp continuous_snd).mul ((h.pow 2).mul ((continuous_const.sub h).pow 2)))

theorem graph_iff (v : Vec d) (w : Tuple d) :
    (v,w) ∈ graph p ↔ ∃ h : v ∈ region (cut p), values p ⟨v,h⟩ = w := by
  have hd (h : v ∈ region (cut p)) (a) :
      (eval v (marker p a))^2*(1-eval v (marker p a))^2 ≠ 0 := by
    obtain ⟨h₁,h₂⟩ := (mem_cut p v).mp h a
    exact mul_ne_zero (pow_ne_zero _ h₁) (pow_ne_zero _ (sub_ne_zero.mpr h₂.symm))
  constructor
  · intro he
    have h : v ∈ region (cut p) := (mem_cut p v).mpr fun a => by
      have hm := he a
      dsimp only at hm
      constructor <;> intro h <;> rw [h] at hm <;> norm_num at hm
    exact ⟨h,funext fun a => (div_eq_iff (hd h a)).mpr (he a)⟩
  rintro ⟨h,rfl⟩ a
  exact (div_mul_cancel₀ _ (hd h a)).symm

end Markers

end AffinePrincipal
end
end ZilberPink.Coordinates
