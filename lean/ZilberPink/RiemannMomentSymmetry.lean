import ZilberPink.RiemannMomentLaws
import ZilberPink.ACXRational

/-!
# Descending joint symmetric polynomials in coordinates of a fiber
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
namespace Sheets
variable {Ω : Type} [TopologicalSpace Ω] {P : Finset ℂ} {π : Ω → punctured P}
    (S : Sheets π)

variable [T2Space Ω] {n : ℕ} {f : Ω → Fin n → ℂ}

theorem joint_polynomial (hf : ∀ j, S.Controlled (fun x => f x j))
    (p : MvPolynomial (S.I × Fin n) ℂ)
    (hs : ∀ (u : S.I → Fin n → ℂ) (e : Equiv.Perm S.I),
      MvPolynomial.eval (uncurry (u ∘ e)) p = MvPolynomial.eval (uncurry u) p) :
    ∃ q : Polynomial ℂ, ∀ t, q.eval t.val = MvPolynomial.eval (uncurry (f ∘ S.list t)) p := by
  classical
  let g := fun t : punctured P => MvPolynomial.eval (uncurry (f ∘ S.list t)) p
  let F := fun u => if h : u ∉ P then g ⟨u,h⟩ else 0
  have he (t : punctured P) : F t.val = g t := dif_pos t.property
  have ha (t : punctured P) : AnalyticAt ℂ F t.val := by
    let a := fun z i => f (S.branch t i z)
    have hk (i : S.I × Fin n) : AnalyticAt ℂ (fun z => uncurry (a z) i) t.val :=
      (hf i.2).along t i.1
    have hg : AnalyticAt ℂ (fun z => MvPolynomial.eval (uncurry (a z)) p) t.val :=
      AnalyticAt.aeval_mvPolynomial hk p
    apply hg.congr
    filter_upwards [S.branch_eq_list t,(isOpen_punctured P).eventually_mem t.property] with z h hz
    let v : punctured P := ⟨z,hz⟩
    obtain ⟨e,he'⟩ := h v rfl
    have hh : a z = (f ∘ S.list v) ∘ e := funext fun i => congrArg f (he' i)
    exact (congrArg (fun x => MvPolynomial.eval (uncurry x) p) hh).trans ((hs _ e).trans (he v).symm)
  have hk (i : S.I × Fin n) : Grows Subtype.val (fun t => uncurry (f ∘ S.list t) i) :=
    (hf i.2).listed i.1
  obtain ⟨C,N,hC,h⟩ := Grows.polynomial hk p
  have hb (t : punctured P) : ‖F t.val‖ ≤ C * (1+‖t.val‖)^N := by rw [he]; exact h t
  obtain ⟨q,hq⟩ := Fuchsian.polynomial_on_line hC
    (fun z hz => ha ⟨z,hz⟩) (fun z hz => hb ⟨z,hz⟩)
  exact ⟨q,fun t => (hq t.val t.property).symm.trans (he t)⟩

end Sheets

end
end ZilberPink.RiemannCover
