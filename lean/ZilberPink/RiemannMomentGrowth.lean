import ZilberPink.RiemannMomentArray
import ZilberPink.RiemannModelMonic
import ZilberPink.RootProductBound

/-!
# Polynomial growth of all coordinates throughout a fixed parameter fiber
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
namespace Moments
open Coordinates
variable {n d m : ℕ}

open Polynomial

def univariate (a : Param n m) (b : Entry n) : Poly :=
  ∑ i : Fin m, C (∑ j : Fin m, C (a (index n m (b,i,j))) * X^j.val) * X^i.val

theorem eval_poly (a : Param n m) (b : Entry n) (t w : ℂ) :
    (univariate a b).eval₂ (evalRingHom t) w = value a b t w := by
  change eval₂RingHom (evalRingHom t) w (univariate a b) = _
  simp [univariate,value,map_sum,map_mul,map_pow]

theorem monic {P : Finset ℂ} {a : Param n m} (h : a ∈ Good d P) (k : Fin n) :
    (univariate a (k,none)).Monic := by
  refine Sheets.monic_of_fibers (P := P) fun t => ?_
  obtain ⟨v,hv⟩ := h _ t.property
  have he : (univariate a (k,none)).map (evalRingHom t.val) = table v (k,none) := by
    apply Polynomial.funext
    intro w
    rw [eval_map,eval_poly,hv.2,eval_table]
  rw [he]
  exact monic_prod_X_sub_C (fun i => v i k) Finset.univ

theorem monic_grows {p : Poly} (h : p.Monic) {Y : Type} {z f : Y → ℂ}
    (he : ∀ y, p.eval₂ (evalRingHom (z y)) (f y) = 0) : Grows z f := by
  let e : Polynomial ℂ →+* PrimeChart.Pol 1 := eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
  obtain ⟨C,hC,N,h⟩ := PrimeChart.specialized_roots_bound (h.map e)
  refine ⟨C,N,hC.le,fun y => ?_⟩
  let a : Vec 1 := fun _ => z y
  have hk : (MvPolynomial.eval a).comp e = evalRingHom (z y) := by ext <;> simp [e,a]
  have ht : (p.map e).eval₂ (MvPolynomial.eval a) (f y) = 0 := by rw [eval₂_map,hk,he]
  have h' := h a (f y) ht
  have ha : ‖a‖ ≤ ‖z y‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => le_rfl
  exact h'.trans (by gcongr)

end Moments

end
end ZilberPink.RiemannCover
