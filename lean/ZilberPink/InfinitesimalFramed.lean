import ZilberPink.InfinitesimalProfile

/-!
# The marked comparison equation is a finite linear test
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

open PlaneFlag
variable {P : Finset ℂ} {d : Fin r → ℤ} {N M Q R : PolMat r} {t : ℂ}

variable {x : ℂ} {E : Mat r}

def Framed (P : Finset ℂ) (A B : ℂ → Mat r) (x : ℂ) (E : Mat r) :=
  ∃ F, Solution P A B F ∧ F x = E

def Witness (P : Finset ℂ) (d : Fin r → ℤ) (N M : PolMat r) (x : ℂ) (E : Mat r) (Q : PolMat r) :=
  Profile d P.card Q ∧ operator P N Q = M ∧ evaluate Q x = poles P x • E

theorem Witness.framed (h : Witness P d N M x E Q) (ht : x ∉ P)
    (ha : Clears P 1 N A) (hb : Clears P 2 M B) : Framed P A B x E := by
  refine ⟨overPoles P 1 Q,(equation_iff ha hb (clears_overPoles P 1 Q)).mpr h.2.1,?_⟩
  rw [overPoles,pow_one,h.2.2,smul_smul,inv_mul_cancel₀ ((poles_ne_zero P x).mpr ht),one_smul]

theorem framed_iff (ht : x ∉ P) (hs : NormalSplit P A d) (ha : Clears P 1 N A)
    (hb : Clears P 2 M B) (hd : Profile d (2*(P.card:ℤ)-1) M) :
    Framed P A B x E ↔ ∃ Q, Witness P d N M x E Q := by
  constructor
  · rintro ⟨F,h,hx⟩
    obtain ⟨Q,he,hq⟩ := h.numerator hs (hd.forcing hb)
    have hQ : Clears P 1 Q F := fun t ht => by rw [pow_one,he t ht]
    exact ⟨Q,hq,(equation_iff ha hb hQ).mp h,by rw [he x ht,hx]⟩
  rintro ⟨Q,h⟩
  exact h.framed ht ha hb

open DiskFlow

theorem unique_germ {G : ℂ → Mat r} (hx : x ∉ P) (ha : AnalyticAt ℂ A x) (he : F x = G x)
    (h : Solution P A B F) (k : Solution P A B G) : F =ᶠ[𝓝 x] G := by
  obtain ⟨U,_,hu⟩ := exists_fundamental ha
  let H := fun t => F t - G t
  have hi : ∀ᶠ t in 𝓝 x, Between A A H t := by
    filter_upwards [P.finite_toSet.isClosed.isOpen_compl.eventually_mem hx] with t ht
    apply ((h t ht).sub (k t ht)).congr_deriv
    simp only [H,mul_sub,sub_mul]
    abel
  have hj := connected_germ hu hu hi
  rw [show H x = 0 from sub_eq_zero.mpr he,mul_zero,zero_mul] at hj
  filter_upwards [hj] with t ht
  apply sub_eq_zero.mp
  simpa only [H,connect,mul_zero,zero_mul] using ht

theorem Witness.unique (h : Witness P d N M x E Q) (k : Witness P d N M x E R) (hx : x ∉ P) : Q = R := by
  have ha := clears_overPoles P 1 N
  have hb := clears_overPoles P 2 M
  have hq := (equation_iff ha hb (clears_overPoles P 1 Q)).mpr h.2.1
  have hr := (equation_iff ha hb (clears_overPoles P 1 R)).mpr k.2.1
  have hi : AnalyticAt ℂ (overPoles P 1 N) x := by
    have hd : DifferentiableOn ℂ (overPoles P 1 N) (↑P : Set ℂ)ᶜ := fun t ht =>
      (ha.differentiable ht).differentiableWithinAt
    exact hd.analyticAt (P.finite_toSet.isClosed.isOpen_compl.mem_nhds hx)
  have he : overPoles P 1 Q x = overPoles P 1 R x := by rw [overPoles,overPoles,h.2.2,k.2.2]
  have hh : evaluate Q =ᶠ[𝓝 x] evaluate R := by
    filter_upwards [unique_germ hx hi he hq hr,P.finite_toSet.isClosed.isOpen_compl.eventually_mem hx] with t ht ht'
    rw [clears_overPoles P 1 Q t ht',clears_overPoles P 1 R t ht',ht]
  apply Matrix.ext
  intro i j
  have h₁ (q : Polynomial ℂ) : AnalyticOnNhd ℂ q.eval univ := fun _ _ => analyticAt_id.aeval_polynomial _
  have h₂ : (Q i j).eval =ᶠ[𝓝 x] (R i j).eval := hh.mono fun _ ht => congrArg (fun C : Mat r => C i j) ht
  exact Polynomial.funext ((h₁ (Q i j)).eq_of_eventuallyEq (h₁ (R i j)) h₂ |> congrFun)

end Infinitesimal
end
end ZilberPink.Fuchsian
