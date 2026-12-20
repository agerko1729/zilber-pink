import ZilberPink.SpinJetTruncate

/-!
# Comparing infinitesimal identities along an algebraic branch

Clearing the vertical derivative permits the selected center
to be a singular point of the polynomial equation.
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Drift

variable {δ : ArithmeticDerivation} {x : ℂ} {n : ℕ} {f g u v : ℂ → ℂ}

open MvPolynomial

theorem exists_plane (δ : ArithmeticDerivation) (p : MvPolynomial (Fin 2) ℂ) :
    ∃ d : MvPolynomial (Fin 2) ℂ, ∀ {n x f g}, Drift δ n x f g →
      Drift δ n x (fun t => eval ![t,f t] p)
        (fun t => eval ![t,f t] d + eval ![t,f t] (pderiv 1 p) * g t) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨C (δ c),fun {n x f g} _ => ?_⟩
    simpa using const (δ:=δ) (n:=n) (x:=x) c
  | add p q hp hq =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hq
    refine ⟨u+v,fun h => ((hu h).add (hv h)).congr ?_ ?_⟩
    · exact .of_forall fun t => by simp
    exact .of_forall fun t => by simp only [map_add];ring
  | mul_X p j hp =>
    obtain ⟨u,hu⟩ := hp
    refine ⟨u*X j,?_⟩
    intro n x f g h
    fin_cases j
    · refine ((hu h).mul ident).congr ?_ ?_
      · exact .of_forall fun t => by simp
      exact .of_forall fun t => by simp;ring
    refine ((hu h).mul h).congr ?_ ?_
    · exact .of_forall fun t => by simp
    exact .of_forall fun t => by simp;ring

theorem mult_zero (h : Drift δ n x (fun _ => 0) g) (hu : AnalyticAt ℂ u x) :
    Drift δ n x (fun _ => 0) (fun t => u t * g t) := by
  obtain ⟨v,hv⟩ := exists_truncation δ n hu
  simpa using hv.mul h

theorem implicit {a b c d : ℂ → ℂ} (hf : AnalyticAt ℂ f x)
    (hb : AnalyticAt ℂ b x) (hd : AnalyticAt ℂ d x)
    (h₁ : ∀ {n g}, Drift δ n x f g → Drift δ n x (fun _ => 0) (fun t => a t + b t * g t))
    (h₂ : ∀ {n g}, Drift δ n x f g → Drift δ n x (fun _ => 0) (fun t => c t + d t * g t)) :
    ∀ᶠ t in 𝓝 x, b t * c t = d t * a t := by
  have he (n : ℕ) : Drift δ n x (fun _ => 0) (fun t => b t*c t - d t*a t) := by
    obtain ⟨g,hg⟩ := exists_truncation δ n hf
    refine (((h₂ hg).mult_zero hb).sub ((h₁ hg).mult_zero hd)).congr ?_ ?_
    · exact .of_forall fun _ => sub_self 0
    exact .of_forall fun _ => by ring
  exact (unique he (fun _ => zero) .rfl).mono fun _ ht => sub_eq_zero.mp ht

end Drift
end
end ZilberPink.Fuchsian.SpinSquare
