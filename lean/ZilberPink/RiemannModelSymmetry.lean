import ZilberPink.RiemannModelControlled
import ZilberPink.ACXRational

/-!
# Symmetric polynomial tests on fiber values descend to polynomials on the line
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
namespace Sheets
variable {Ω : Type} [TopologicalSpace Ω] {P : Finset ℂ} {π : Ω → punctured P}
    (S : Sheets π)

variable [T2Space Ω] {f : Ω → ℂ}

theorem symmetric_polynomial (hf : S.Controlled f) (p : MvPolynomial S.I ℂ)
    (hs : ∀ (u : S.I → ℂ) (e : Equiv.Perm S.I),
      MvPolynomial.eval (u ∘ e) p = MvPolynomial.eval u p) :
    ∃ q : Polynomial ℂ, ∀ t, q.eval t.val = MvPolynomial.eval (f ∘ S.list t) p := by
  classical
  let g := fun t : punctured P => MvPolynomial.eval (f ∘ S.list t) p
  let F := fun u => if h : u ∉ P then g ⟨u,h⟩ else 0
  have he (t : punctured P) : F t.val = g t := dif_pos t.property
  have ha (t : punctured P) : AnalyticAt ℂ F t.val := by
    let a := fun z i => f (S.branch t i z)
    have hg : AnalyticAt ℂ (fun z => MvPolynomial.eval (a z) p) t.val :=
      AnalyticAt.aeval_mvPolynomial (hf.along t) p
    apply hg.congr
    filter_upwards [S.branch_eq_list t,(isOpen_punctured P).eventually_mem t.property] with z h hz
    let v : punctured P := ⟨z,hz⟩
    obtain ⟨e,he'⟩ := h v rfl
    have hh : a z = (f ∘ S.list v) ∘ e := funext fun i => congrArg f (he' i)
    exact (congrArg (fun x => MvPolynomial.eval x p) hh).trans ((hs _ e).trans (he v).symm)
  obtain ⟨C,N,hC,h⟩ := Grows.polynomial (v := fun t => f ∘ S.list t) hf.listed p
  have hb (t : punctured P) : ‖F t.val‖ ≤ C * (1+‖t.val‖)^N := by rw [he]; exact h t
  obtain ⟨q,hq⟩ := Fuchsian.polynomial_on_line hC
    (fun z hz => ha ⟨z,hz⟩) (fun z hz => hb ⟨z,hz⟩)
  exact ⟨q,fun t => (hq t.val t.property).symm.trans (he t)⟩

theorem trace_polynomial (hf : S.Controlled f) :
    ∃ q : Polynomial ℂ, ∀ t, q.eval t.val = ∑ i, f (S.list t i) := by
  let p : MvPolynomial S.I ℂ := ∑ i, MvPolynomial.X i
  have hp (u) : MvPolynomial.eval u p = ∑ i, u i := by simp [p]
  obtain ⟨q,hq⟩ := S.symmetric_polynomial hf p (fun u e => by rw [hp,hp]; exact Equiv.sum_comp e u)
  exact ⟨q,fun t => (hq t).trans (hp _)⟩

end Sheets

end
end ZilberPink.RiemannCover
