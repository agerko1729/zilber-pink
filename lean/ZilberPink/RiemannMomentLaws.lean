import ZilberPink.RiemannModelNorm

/-!
# The fiber polynomial and its interpolation numerators
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
namespace Moments
open Coordinates
variable {n d m : ℕ}

abbrev Entry (n : ℕ) := Fin n × Option (Option (Fin n))
abbrev Rows (d n : ℕ) (R : Type) := Fin d → Fin n → R
variable {R T : Type} [CommRing R] [CommRing T]

def skip (v : Rows d n R) (k : Fin n) (w : R) (i : Fin d) :=
  ∏ j, if i = j then 1 else w - v j k

/-- The product, its derivative, and the numerator for each output coordinate. -/
def form (v : Rows d n R) (b : Entry n) (w : R) :=
  match b.2 with
  | none => ∏ i, (w - v i b.1)
  | some none => ∑ i, skip v b.1 w i
  | some (some j) => ∑ i, v i j * skip v b.1 w i

def convertRows (f : R → T) (v : Rows d n R) : Rows d n T := fun i j => f (v i j)

theorem map_skip (f : R →+* T) (v : Rows d n R) (k w i) :
    f (skip v k w i) = skip (convertRows f v) k (f w) i := by
  simp only [skip,convertRows,map_prod,apply_ite,map_one,map_sub]

theorem map_form (f : R →+* T) (v : Rows d n R) (b w) :
    f (form v b w) = form (convertRows f v) b (f w) := by
  rcases b with ⟨k,_|(_|j)⟩ <;>
    simp only [form,map_prod,map_sub,map_sum,map_mul,map_skip,convertRows]

theorem skip_perm (v : Rows d n R) (k w i) (e : Equiv.Perm (Fin d)) :
    skip (v ∘ e) k w i = skip v k w (e i) := by
  unfold skip
  rw [← Equiv.prod_comp e (fun j => if e i = j then 1 else w - v j k)]
  simp only [Function.comp_apply,Equiv.apply_eq_iff_eq]

theorem form_perm (v : Rows d n R) (b w) (e : Equiv.Perm (Fin d)) :
    form (v ∘ e) b w = form v b w := by
  rcases b with ⟨k,_|(_|j)⟩
  · exact Equiv.prod_comp e (fun i => w - v i k)
  · simp only [form,skip_perm]
    exact Equiv.sum_comp e (skip v k w)
  simp only [form,skip_perm,Function.comp_apply]
  exact Equiv.sum_comp e (fun i => v i j * skip v k w i)

end Moments

end
end ZilberPink.RiemannCover
