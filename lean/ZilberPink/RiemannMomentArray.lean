import ZilberPink.RiemannMomentCoefficients

/-!
# A finite coefficient vector for the family of chart presentations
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

abbrev Key (n m : ℕ) := Entry n × Fin m × Fin m
abbrev width (n m : ℕ) := Fintype.card (Key n m)
def index (n m : ℕ) := Fintype.equivFin (Key n m)
abbrev Param (n m : ℕ) := Vec (width n m)

def value {R : Type} [CommRing R] (a : Fin (width n m) → R) (b : Entry n) (t w : R) :=
  ∑ i : Fin m, (∑ j : Fin m, a (index n m (b,i,j)) * t^j.val) * w^i.val

theorem map_value {R T : Type} [CommRing R] [CommRing T] (h : R →+* T)
    (a : Fin (width n m) → R) (b : Entry n) (t w : R) :
    h (value a b t w) = value (h ∘ a) b (h t) (h w) := by
  simp only [value,map_sum,map_mul,map_pow,Function.comp_apply]

theorem encode (p : Entry n → Poly) :
    ∃ m, ∃ a : Param n m, ∀ b t w, value a b t w = (p b).eval₂ (evalRingHom t) w := by
  let D := fun b => (p b).natDegree + (p b).support.sup fun i => ((p b).coeff i).natDegree
  let m := Finset.univ.sup D + 1
  have hD (b) : D b < m := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ b))
  have hd (b) : (p b).natDegree < m := (Nat.le_add_right ..).trans_lt (hD b)
  have he (b) (i : ℕ) : ((p b).coeff i).natDegree < m := by
    by_cases h : i ∈ (p b).support
    · exact (Finset.le_sup (f := fun j => ((p b).coeff j).natDegree) h).trans_lt
        ((Nat.le_add_left ..).trans_lt (hD b))
    have h' : (p b).coeff i = 0 := not_ne_iff.mp (mt mem_support_iff.mpr h)
    rw [h',natDegree_zero]
    exact Nat.zero_lt_succ _
  let g := fun k : Key n m => ((p k.1).coeff k.2.1.val).coeff k.2.2.val
  refine ⟨m,g ∘ (index n m).symm,fun b t w => ?_⟩
  rw [eval₂_eq_sum_range' _ (hd b),← Fin.sum_univ_eq_sum_range]
  unfold value
  refine Finset.sum_congr rfl fun i _ => congrArg (· * w^i.val) ?_
  change _ = ((p b).coeff i.val).eval t
  rw [eval_eq_sum_range' (he b _),← Fin.sum_univ_eq_sum_range]
  simp only [Function.comp_apply,Equiv.symm_apply_apply,g]

def Presents (a : Param n m) (t : ℂ) (v : Rows d n ℂ) : Prop :=
  (∃ k, Injective (fun i => v i k)) ∧ ∀ b w, value a b t w = form v b w

def Good (d : ℕ) (P : Finset ℂ) : Set (Param n m) :=
  {a | ∀ t ∉ P, ∃ v : Rows d n ℂ, Presents a t v}

end Moments

end
end ZilberPink.RiemannCover
