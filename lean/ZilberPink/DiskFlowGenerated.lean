import ZilberPink.GaugeEquations
import ZilberPink.DiskFlowConst

/-!
# An algebra of holomorphic germs with finite-dimensional initial data
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FilteredLine

namespace DifferentialTests

open MvPolynomial
variable {Y I : Type} {L : I → Y → ℂ → ℂ} {x : ℂ} {u v : Y → ℂ → ℂ}

/-- The generators are coordinates of a solution, including constant
parameters. Coefficient germs are holomorphic and independent of the
solution. -/
inductive Generated (L : I → Y → ℂ → ℂ) (x : ℂ) : (Y → ℂ → ℂ) → Prop
  | known {f : ℂ → ℂ} (h : AnalyticAt ℂ f x) : Generated L x (fun _ => f)
  | coord (i : I) : Generated L x (L i)
  | add {u v : Y → ℂ → ℂ} (h : Generated L x u) (k : Generated L x v) : Generated L x (fun y t => u y t + v y t)
  | sub {u v : Y → ℂ → ℂ} (h : Generated L x u) (k : Generated L x v) : Generated L x (fun y t => u y t - v y t)
  | mul {u v : Y → ℂ → ℂ} (h : Generated L x u) (k : Generated L x v) : Generated L x (fun y t => u y t * v y t)
  | congr {u v : Y → ℂ → ℂ} (h : Generated L x u) (he : ∀ y, u y =ᶠ[𝓝 x] v y) : Generated L x v

namespace Generated

theorem const (c : ℂ) : Generated L x (fun _ _ => c) := known analyticAt_const

theorem sum {J : Type} [Fintype J] {f : J → Y → ℂ → ℂ} (h : ∀ j, Generated L x (f j)) :
    Generated L x (fun y t => ∑ j, f j y t) := by
  classical
  have hh (s : Finset J) : Generated L x (fun y t => ∑ j ∈ s, f j y t) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (const (L := L) (x := x) 0)
    | insert j s hn ih => simpa only [Finset.sum_insert hn] using (h j).add ih
  exact hh _

theorem analytic (h : Generated L x u) (hl : ∀ i y, AnalyticAt ℂ (L i y) x) (y : Y) :
    AnalyticAt ℂ (u y) x := by
  induction h with
  | known h => exact h
  | coord i => exact hl i y
  | add _ _ ih ik => exact ih.add ik
  | sub _ _ ih ik => exact ih.sub ik
  | mul _ _ ih ik => exact ih.mul ik
  | congr _ he ih => exact ih.congr (he y)

theorem polynomial (h : Generated L x u) :
    ∃ p : MvPolynomial I ℂ, ∀ y, u y x = eval (fun i => L i y x) p := by
  induction h with
  | @known f _ => exact ⟨C (f x),by simp⟩
  | coord i => exact ⟨X i,by simp⟩
  | add _ _ ih ik =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := ik
    exact ⟨p+q,fun y => by simp only [hp,hq,map_add]⟩
  | sub _ _ ih ik =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := ik
    exact ⟨p-q,fun y => by simp only [hp,hq,map_sub]⟩
  | mul _ _ ih ik =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := ik
    exact ⟨p*q,fun y => by simp only [hp,hq,map_mul]⟩
  | congr _ he ih =>
    obtain ⟨p,hp⟩ := ih
    exact ⟨p,fun y => (he y).self_of_nhds.symm.trans (hp y)⟩

end Generated

end DifferentialTests

end FilteredLine
end
end ZilberPink.Fuchsian
