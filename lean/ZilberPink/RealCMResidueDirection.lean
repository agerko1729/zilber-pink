import ZilberPink.RealCMResidueRatio
import ZilberPink.RealCMResidueLeading
import ZilberPink.RealScaleCountable

/-!
# A real direction preserving nonvanishing at every algebraic slope
-/

namespace ZilberPink.Legendre.RealCM

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates Precision MvPolynomial
variable {k : ℕ} {L : Ultrafilter ℕ} {m : ℕ → ℕ} (hm : Tendsto m (L : Filter ℕ) atTop)
    {x : ℕ → Vec k} (hx : ∀ i, InRange m (fun n => x n i)) {j : Fin k}
local notation "D" => cuspScale hm

def sampleTuple : Fin k → (D).R := fun i => sample hm (hx i)

theorem real_ratios (h : Principal m (fun n => x n j)) :
    ∃ v : Vec k, (∀ i, (v i).im = 0) ∧ v j ≠ 0 ∧
      (∀ p : Poly k, (D).reduce ((D).ev (sampleTuple hm hx) p) = 0 → eval v p = 0) ∧
      ∀ i (a : ℂ), IsAlgebraic ℚ a → v j = a*v i →
        a = 1 ∧ ∀ᶠ n in (L : Filter ℕ), jInvariant (x n j) = jInvariant (x n i) := by
  let y := sampleTuple hm hx
  let f := fun (i : Fin k) (a : ℂ) => (X j - C a * X i : Poly k)
  let S := insert (X j) (⋃ i, f i '' {a | IsAlgebraic ℚ a})
  have hS : S.Countable := (countable_iUnion fun i => (Algebraic.countable ℚ ℂ).image (f i)).insert _
  let T := {p ∈ S | (D).reduce ((D).ev y p) ≠ 0}
  have hT : T.Countable := hS.mono fun _ h => h.1
  have hy (i : Fin k) : Negligible (D).L (D).u (D).g (fun n => (((y i).val n).im:ℂ)) :=
    (hx i).imaginary_small hm
  obtain ⟨v,hv,hp,ht⟩ := RealScale.Data.exists_real_avoiding hy hT (fun _ h => h.2)
  have hh (p : Poly k) (he : p ∈ S) (hn : eval v p = 0) : (D).reduce ((D).ev y p) = 0 := by
    by_contra h
    exact ht _ ⟨he,h⟩ hn
  refine ⟨v,hv,?_,hp,?_⟩
  · intro hn
    have he := hh (X j) (mem_insert _ _) (by rwa [eval_X])
    rw [RealScale.Data.ev,eval₂Hom_X'] at he
    exact h.nonzero hm (hx j) he
  intro i a ha he
  have hu := hh (f i a) (mem_insert_of_mem _ (mem_iUnion.mpr ⟨i,a,ha,rfl⟩))
    (by simp only [f,map_sub,map_mul,eval_X,eval_C,he,sub_self])
  simp only [f,map_sub,map_mul,RealScale.Data.ev,eval₂Hom_C,eval₂Hom_X',sub_eq_zero] at hu
  exact ⟨h.ratio_eq_one hm (hx j) (hx i) ha hu,h.ratio hm (hx j) (hx i) ha hu⟩
end
end ZilberPink.Legendre.RealCM
