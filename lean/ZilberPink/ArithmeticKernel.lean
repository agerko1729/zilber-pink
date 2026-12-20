import ZilberPink.GapDirections
import ZilberPink.InfinitesimalJacobian

/-!
# Ranks and regular scalar operations on an arithmetic relation chart
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ArithmeticKernel

open MinorCorrection Matrix
variable {n h : ℕ} {p : Vec h} {C : Specialization.Chart p n}
    {I J : Type} [Fintype I] [Fintype J] {A : Vec n → Matrix I J ℂ}
local notation "k₀" => algebraicClosure ℚ ℂ

def Regular (C : Specialization.Chart p n) (A : Vec n → Matrix I J ℂ) :=
  ∀ i j, RegularOverAlgebraics C.g (fun t => A t i j)

theorem regular_rat (q : ℚ) : RegularOverAlgebraics C.g (fun _ => (q:ℂ)) := by
  simpa using RegularOverAlgebraics.polynomial (z := C.g) (MvPolynomial.C (q:k₀))

theorem regular_sub {u v : Vec n → ℂ} (hu : RegularOverAlgebraics C.g u)
    (hv : RegularOverAlgebraics C.g v) : RegularOverAlgebraics C.g (fun t => u t - v t) := by
  simpa only [Rat.cast_neg,Rat.cast_one,neg_one_mul,sub_eq_add_neg] using hu.add ((regular_rat (-1)).mul hv)

omit [Fintype I] in
theorem Regular.apply (hA : Regular C A) {v : Vec n → J → ℂ}
    (hv : ∀ j, RegularOverAlgebraics C.g (fun t => v t j)) (i : I) :
    RegularOverAlgebraics C.g (fun t => (A t).mulVec (v t) i) :=
  RegularOverAlgebraics.sum _ fun j => (hA i j).mul (hv j)

theorem Regular.rank (hA : Regular C A) : ∀ᶠ t in 𝓝 0, (A t).rank = (A 0).rank := by
  let z := fun t (k : I × J) => A t k.1 k.2
  let e := fun t => MvPolynomial.eval₂Hom (algebraMap k₀ ℂ) (z t)
  let B : Matrix I J (MvPolynomial (I × J) k₀) := fun i j => MvPolynomial.X (i,j)
  have he t : B.map (e t) = A t := Matrix.ext fun _ _ => MvPolynomial.eval₂_X ..
  have hz : AlgebraicRelationsPersist z := C.relations.of_regular fun k => hA k.1 k.2
  obtain ⟨a,b,hd⟩ := exists_fullRank_minor (A 0)
  have hm := RegularOverAlgebraics.matrix_det (A := fun t => (A t).submatrix a b)
    (fun i j => hA (a i) (b j))
  filter_upwards [hz.simultaneous,(hm.analyticAt C.analytic).continuousAt.eventually_ne hd] with t ht hdet
  have hs : Fuchsian.Infinitesimal.Equations.Specializes (e 0) (e t) := ht
  have hl := hs.rank B
  rw [he,he] at hl
  have hr : ((A t).submatrix a b).rank = (A 0).rank := by
    simpa using (linearIndependent_rows_of_det_ne_zero hdet).rank_matrix
  exact le_antisymm hl (hr.ge.trans ((A t).rank_submatrix_le a b))

end ArithmeticKernel
end
end ZilberPink.Coordinates
