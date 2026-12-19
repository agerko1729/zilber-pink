import ZilberPink.RiemannInterpolation

/-!
# Regular local expressions for holomorphic coordinates of polynomial growth
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
namespace Sheets
variable {Ω : Type} [TopologicalSpace Ω] {P : Finset ℂ} {π : Ω → punctured P}
    (S : Sheets π)

open Coordinates Moments Polynomial
variable [T2Space Ω] {n : ℕ} {u : Ω → Vec n} {f : Ω → ℂ}
  (hi : Injective u) (hc : ∀ j, S.Controlled (fun x => u x j))
  (b : PrimeChart.Pol n) (hb : ∀ x, MvPolynomial.eval (u x) b = (π x).val)

include hi hc hb in
theorem ratio (h : S.Controlled f) (x : Ω) :
    ∃ p q : PrimeChart.Pol n, MvPolynomial.eval (u x) q ≠ 0 ∧
      ∀ y, MvPolynomial.eval (u y) p = f y * MvPolynomial.eval (u y) q := by
  obtain ⟨r,hr,hg⟩ := S.separate_at hi x
  obtain ⟨p,q,hq,hpq⟩ := S.interpolation_pair h (Controlled.polynomial hc r) x
    (fun y hy he => (hg y hy he).trans_ne hr.symm)
  let sub := fun s : Moments.Poly => s.eval₂ (eval₂RingHom MvPolynomial.C b) r
  have hv (s : Moments.Poly) (y : Ω) :
      MvPolynomial.eval (u y) (sub s) =
        s.eval₂ (evalRingHom (π y).val) (MvPolynomial.eval (u y) r) := by
    have he : (MvPolynomial.eval (u y)).comp (eval₂RingHom MvPolynomial.C b) =
        evalRingHom (π y).val := by ext <;> simp [hb]
    unfold sub
    rw [hom_eval₂,he]
  exact ⟨sub p,sub q,by rwa [hv],fun y => by rw [hv,hv]; exact hpq y⟩

end Sheets

end
end ZilberPink.RiemannCover
