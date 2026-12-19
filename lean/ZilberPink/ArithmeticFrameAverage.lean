import ZilberPink.ArithmeticFrameMonomials

namespace ZilberPink.ArithmeticFrame

open Set Function Filter
open scoped Topology
noncomputable section

open RiemannCover Matrix
namespace Deck
variable {P : Finset ℂ} {n m : ℕ} {M : Model P n} {G : Type} [Group G] [Fintype G]
    (D : Deck M G)

abbrev Square (m : ℕ) := Matrix (Fin m) (Fin m) ℂ

def average (ρ : G → Square m) (x : M.Ω) (u : Word G n) : Square m :=
  ∑ g, monomial M u (D.act g⁻¹ x) • ρ g

theorem average_good [ConnectedSpace M.Ω] (h : M.IsArithmetic) {ρ : G → Square m}
    (hρ : ∀ g i j, IsAlgebraic ℚ (ρ g i j)) (u : Word G n) (i j : Fin m) :
    Good h (fun x => D.average ρ x u i j) := by
  simp only [average,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  refine Good.sum _ fun g => ?_
  exact ((good h u).deck (D.arrow g⁻¹)).mul (Good.const h ⟨_,mem_algebraicClosure_iff.mpr (hρ g i j)⟩)

/-- Pointwise spanning needs no irreducibility of the representation. -/
theorem average_identity [DecidableEq G] (x : M.Ω) :
    ∃ c : Word G n → ℂ, ∀ (ρ : G → Square m), ρ 1 = 1 → ∑ u, c u • D.average ρ x u = 1 := by
  obtain ⟨c,hc⟩ := D.interpolate x
  refine ⟨c,fun ρ h => ?_⟩
  simp only [average,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul,hc,inv_eq_one,ite_smul,one_smul,zero_smul]
  simpa using h

private theorem change_variable (ρ : G → Square m) (g : G) (x : M.Ω) (u : Word G n) :
    D.average ρ (D.act g x) u = D.average (fun a => ρ (g*a)) x u := by
  unfold average
  rw [← Equiv.sum_comp (Equiv.mulLeft g)]
  refine Finset.sum_congr rfl fun a _ => ?_
  change monomial M u (D.act (g*a)⁻¹ (D.act g x)) • ρ (g*a) = _
  rw [show D.act (g*a)⁻¹ (D.act g x) = D.act ((g*a)⁻¹*g) x from (D.mul _ _ _).symm]
  simp

variable (ρ : G →* Square m)

theorem average_left (g : G) (x : M.Ω) (u : Word G n) :
    D.average ρ (D.act g x) u = ρ g * D.average ρ x u := by
  rw [D.change_variable]
  simp only [average,map_mul,Finset.mul_sum,mul_smul_comm]

theorem average_right (g : G) (x : M.Ω) (u : Word G n) :
    D.average (fun a => ρ a⁻¹) (D.act g x) u = D.average (fun a => ρ a⁻¹) x u * ρ g⁻¹ := by
  rw [D.change_variable]
  simp only [average,_root_.mul_inv_rev,map_mul,Finset.sum_mul,smul_mul_assoc]

end Deck
end
end ZilberPink.ArithmeticFrame
