import ZilberPink.CMTwistMatch
import ZilberPink.CMBadFibers

/-!
# Finite exceptional pairs on curves with CM boundary values
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace AtInfinity

open Polynomial

variable {P Q : Bivar}

theorem finite_regular (h : CMRoots P) (k : CMRoots Q) :
    {z : ℂ × ℂ | z.1 ∈ exceptional ∧ z.2 ∈ exceptional ∧
      regular P z.1 z.2 ∧ regular Q z.2 z.1}.Finite := by
  obtain ⟨S,hS,hu⟩ := h.matching
  obtain ⟨T,hT,hv⟩ := k.matching
  have h₁ := Controls.family hS (fun σ => regular (twist σ P)) (fun σ _ => (h.twist σ).controls)
  have h₂ := Controls.family hT (fun σ => regular (twist σ Q)) (fun σ _ => (k.twist σ).controls)
  apply h₁.finite h₂ (fun _ hz => ⟨hz.1,hz.2.1⟩)
  rintro ⟨x,y⟩ ⟨hx,hy,hp,hq⟩ σ
  obtain ⟨τ,hτ,ha⟩ := hu σ
  obtain ⟨ρ,hρ,hb⟩ := hv σ
  exact ⟨⟨τ,hτ,ha x hx y hy hp⟩,ρ,hρ,hb y hy x hx hq⟩

/-- Use an equation in each order of the variables. For a single
plane curve take the second polynomial with the variables exchanged.
Coefficients are complex, and leading roots can be repeated. -/
theorem finite_relations (h : CMRoots P) (k : CMRoots Q) (hp : NoLines P) (hq : NoLines Q) :
    {z : ℂ × ℂ | z.1 ∈ exceptional ∧ z.2 ∈ exceptional ∧
      value P (jInvariant z.1) (jInvariant z.2) = 0 ∧
      value Q (jInvariant z.2) (jInvariant z.1) = 0}.Finite := by
  apply (((finite_regular h k).union (finite_degenerate h.ne hp)).union
    ((finite_degenerate k.ne hq).image Prod.swap)).subset
  rintro ⟨x,y⟩ ⟨hx,hy,h₁,h₂⟩
  by_cases ha : P.leadingCoeff.eval (jInvariant y) = 0
  · exact Or.inl (Or.inr ⟨hx,hy,h₁,ha⟩)
  by_cases hb : Q.leadingCoeff.eval (jInvariant x) = 0
  · exact Or.inr ⟨(y,x),⟨hy,hx,h₂,hb⟩,rfl⟩
  exact Or.inl (Or.inl ⟨hx,hy,⟨h₁,ha⟩,h₂,hb⟩)

end AtInfinity
end
end ZilberPink.Legendre
