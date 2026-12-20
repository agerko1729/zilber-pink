import ZilberPink.InfinitesimalInfinity
import ZilberPink.GaugePolynomialBasic

/-!
# Uniform numerator bound for a single-valued infinitesimal comparison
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
variable {P : Finset ℂ} {d : Fin r → ℤ}

def Forcing (P : Finset ℂ) (d : Fin r → ℤ) (B : ℂ → Mat r) :=
  (∀ p ∈ P, PoleLE p 2 B) ∧ EndProfile d B

theorem Solution.analytic (h : Solution P A B F) (z : ℂ) (hz : z ∉ P) : AnalyticAt ℂ F z := by
  have hd : DifferentiableOn ℂ F (↑P : Set ℂ)ᶜ := fun y hy =>
    (h y hy).differentiableAt.differentiableWithinAt
  exact hd.analyticAt (P.finite_toSet.isClosed.isOpen_compl.mem_nhds hz)

theorem Solution.simple (h : Solution P A B F) (ha : NormalSplit P A d)
    (hb : ∀ p ∈ P, PoleLE p 2 B) (i j : Fin r) :
    ∃ v, Simple P (fun t => F t i j) v := by
  have hp (p : ℂ) (ht : p ∈ P) : PoleLE p 1 F :=
    pole_bound (ha.finite p ht) (hb p ht) ((eventually_off P p).mono fun t u => h t u)
  choose H hh he using hp
  refine ⟨fun p => if ht : p ∈ P then H p ht p i j else 0,
    fun z hz => analytic_entry (h.analytic z hz) i j,fun p ht => ?_⟩
  refine ⟨fun t => H p ht t i j,analytic_entry (hh p ht) i j,by rw [dif_pos ht],?_⟩
  filter_upwards [he p ht] with t he
  rw [he,weight,pow_one]
  rfl

/-- For a fixed splitting profile and a forcing term with at most
double poles at the mobile finite punctures and a simple pole in
the frame at infinity, every solution on the open curve is rational. -/
theorem Solution.numerator (h : Solution P A B F) (ha : NormalSplit P A d) (hb : Forcing P d B) :
    ∃ Q : PolMat r, (∀ t ∉ P, evaluate Q t = poles P t • F t) ∧
      ∀ i j, Q i j ≠ 0 → ((Q i j).natDegree:ℤ) ≤ P.card + d i - d j := by
  obtain ⟨H,hH,he⟩ := h.leading ha hb.2
  have hk (i j : Fin r) : ∃ q : Polynomial ℂ,
      (∀ z ∉ P, q.eval z = poles P z * F z i j) ∧
      (q ≠ 0 → (q.natDegree:ℤ) ≤ P.card + d i - d j) := by
    obtain ⟨v,hv⟩ := h.simple ha hb.1 i j
    obtain ⟨q,hq,hd⟩ := hv.numerator (he i j) (analytic_entry hH i j)
    exact ⟨q,hq,fun hn => by have := hd hn; omega⟩
  choose Q hQ hd using hk
  exact ⟨Q,fun z hz => Matrix.ext fun i j => hQ i j z hz,hd⟩

end Infinitesimal
end
end ZilberPink.Fuchsian
