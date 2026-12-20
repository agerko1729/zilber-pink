import ZilberPink.AnalyticFiberCritical
import ZilberPink.GaugeGenericTuple

/-!
# Almost every parameter of a tuple chart is on the arithmetic orbit of the center
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Metric Module
namespace LowerDimension
variable {k n d : ℕ} {A : Set (Vec k)} {U : Set (Vec n)} {F : Vec n → Vec k}

theorem small_zeros {f : Vec k → ℂ} (ho : IsOpen A) (hc : IsPreconnected A)
    (hf : AnalyticOnNhd ℂ f A) (hn : ∃ x ∈ A, f x ≠ 0) : Small k {x ∈ A | f x = 0} := by
  cases k with
  | zero =>
    apply (Small.union (d:=0) (A:=fun _ : Empty => (∅ : Set (Vec 0))) isEmptyElim).subset
    obtain ⟨x,hx,hn⟩ := hn
    exact fun y hy => (hn ((congrArg f (Subsingleton.elim x y)).trans hy.2)).elim
  | succ k =>
    obtain ⟨C,hC,ht,hs⟩ := exists_zero_charts ho hc hf hn
    exact (Small.biUnion hC (fun _ hc => .image (by omega) (ht _ hc).2.1)).subset hs

theorem small_off_orbit_of_map {x : Vec n} {f₀ : Vec k → Vec n} (he : f₀ 0 = x) (ho : IsOpen A) (hc : IsPreconnected A)
    (h₀ : 0 ∈ A) (ha : AnalyticOnNhd ℂ f₀ A) (hs : ∀ t ∈ A, Specialization.Specializes x (f₀ t)) :
    Small k {t ∈ A | ¬ ∃ σ : ArithmeticAut, σ ∘ x = f₀ t} := by
  let K := algebraicClosure ℚ ℂ
  let R := MvPolynomial (Fin n) K
  letI : Countable R := GaugeDescent.countable_equations
  let Q := {p : R // MvPolynomial.eval₂ (algebraMap K ℂ) x p ≠ 0}
  let f := fun (p : Q) t => MvPolynomial.eval₂ (algebraMap K ℂ) (f₀ t) p.val
  have h (p : Q) : Small k {y ∈ A | f p y = 0} := by
    have he : f p 0 ≠ 0 := by unfold f;rw [he];exact p.property
    apply small_zeros ho hc _ ⟨0,h₀,he⟩
    intro z hz
    simp only [f,MvPolynomial.eval₂_eq_eval_map]
    exact AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp (ha z hz)) _
  apply (Small.union h).subset
  rintro y ⟨hy,hn⟩
  by_contra he
  apply hn
  refine Specialization.exists_arithmeticAut (hs y hy) ?_
  intro p hp
  by_contra hh
  exact he (mem_iUnion_of_mem (⟨p,hh⟩ : Q) ⟨hy,hp⟩)

theorem small_off_orbit {x : Vec n} (C : Specialization.Chart x k) (ho : IsOpen A) (hc : IsPreconnected A)
    (h₀ : 0 ∈ A) (ha : AnalyticOnNhd ℂ C.g A) (hs : ∀ t ∈ A, Specialization.Specializes x (C.g t)) :
    Small k {t ∈ A | ¬ ∃ σ : ArithmeticAut, σ ∘ x = C.g t} :=
  small_off_orbit_of_map C.center ho hc h₀ ha hs

end LowerDimension
end
end ZilberPink.Coordinates
