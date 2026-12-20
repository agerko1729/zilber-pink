import ZilberPink.LowRealCorrect
import ZilberPink.RealScaleRepresentative

/-!
# Real representatives with a gap for all low-height polynomial sequences
-/

namespace ZilberPink.Precision.LowReal

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates MvPolynomial
variable {d n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ}
    {b : ℕ → Vec d} {x y : ℕ → ℂ}

variable {v : ℕ → Vec n} (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hv : ∀ i, Moderate L u g (fun a => v a i))
include hu hv

theorem real_gap (hr : ∀ a, star (v a) = v a) :
    ∃ w : ℕ → Vec n, (∀ a, star (w a) = w a) ∧
      (∀ i, Negligible L u g (fun a => v a i - w a i)) ∧ Gap L u g w := by
  classical
  obtain ⟨d,j,hj,he⟩ := exists_independent_residue hu v
  let b := fun a => v a ∘ j
  have h (i : Fin n) : ∃ z : ℕ → ℂ, (∀ a, star (z a) = z a) ∧ Negligible L u g (fun a => v a i - z a) ∧
      (i ∈ range j → ∀ a, z a = v a i) ∧ (i ∉ range j → Root L u b z) := by
    have hs (a) : star (v a i) = v a i := congrFun (hr a) i
    by_cases hi : i ∈ range j
    · exact ⟨fun a => v a i,hs,by simpa using negligible_zero L u g,fun _ _ => rfl,fun h => (h hi).elim⟩
    obtain ⟨f,hf,hn,hq⟩ := he i hi
    have hb (a) : star (b a) = b a := funext fun k => congrFun (hr a) (j k)
    obtain ⟨z,hz,hh,ht⟩ := correct_real hu hj (fun k => hv (j k)) hb (hv i) hs hf hn hq
    exact ⟨z,hz,hh,fun h => (hi h).elim,fun _ => ht⟩
  choose z hz hh hc ht using h
  let w := fun a i => z i a
  have hm (i) : Moderate L u g (fun a => w a i) := by
    simpa only [sub_sub_cancel] using (hv i).sub hu (hh i).moderate
  have he (a) : w a ∘ j = v a ∘ j := funext fun i => hc (j i) ⟨i,rfl⟩ a
  refine ⟨w,fun a => funext fun i => hz i a,hh,gap hu hm j (by simpa only [he] using hj) ?_⟩
  simpa only [he] using ht

theorem almost_real_gap (hr : ∀ i, Negligible L u g (fun a => ((v a i).im:ℂ))) :
    ∃ w : ℕ → Vec n, (∀ a, star (w a) = w a) ∧
      (∀ i, Negligible L u g (fun a => v a i - w a i)) ∧ Gap L u g w := by
  let D : RealScale.Data := ⟨L,u,g,hu⟩
  let x : Fin n → D.R := fun i => ⟨_,hv i⟩
  let y := fun i => RealScale.Data.realPart (x i)
  let s := fun a i => D.coord a (y i)
  have hs (a) : star (s a) = s a := funext fun i => (RealScale.Data.realPart_real (x i)).at a
  have he (i) : Negligible L u g (fun a => v a i - s a i) :=
    (D.reduce_eq _ _).mp (RealScale.Data.realPart_reduce (z:=x i) (hr i)).symm
  obtain ⟨w,hw,hh,hg⟩ := real_gap (v:=s) hu (fun i => (y i).property) hs
  exact ⟨w,hw,fun i => by simpa only [sub_add_sub_cancel] using (he i).add hu (hh i),hg⟩
end
end ZilberPink.Precision.LowReal
