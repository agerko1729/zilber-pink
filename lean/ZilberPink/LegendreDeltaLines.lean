import ZilberPink.PeriodSquarePullback
import ZilberPink.TransvectionClassification

/-!
# Affine graphs in the square of the Legendre parameter line
-/

namespace ZilberPink.Legendre.PeriodSquare.AffineGraph

open Set Function Coordinates AffineLine
noncomputable section

def poles (a b : ℂ) : Finset ℂ := twice ∪ Parameter.branches a b

variable {a : ℂ} (ha : a ≠ 0) (b : ℂ)

def first (x : Space (poles a b)) : Space twice :=
  of (coord x) (fun h => coord_notMem x (Finset.mem_union_left _ h))

def second (x : Space (poles a b)) : Space twice :=
  of (a*coord x+b) (fun h => coord_notMem x (Finset.mem_union_right _
    ((Parameter.mem_branches ha b _).mpr (by simpa [twice] using h))))

private theorem regular_linear {P : Finset ℂ} (f : Space P → Space twice) (u v : ℂ)
    (he : ∀ x, coord (f x) = u*coord x+v) : (model P).RegularInCharts L f := by
  intro x
  let p : MvPolynomial (Fin 2) ℂ := MvPolynomial.C u * MvPolynomial.X 1 + MvPolynomial.C v
  refine ⟨univ,0,0,![1,p],fun _ => 1,isOpen_univ,mem_univ _,fun y _ => ?_⟩
  refine ⟨by simp,one_ne_zero,fun j => ?_⟩
  fin_cases j
  · simp [L]
  simpa [L,p] using he y

theorem regular_first : (model (poles a b)).RegularInCharts L (first b) :=
  regular_linear (first b) 1 0 (by simp [first])

theorem regular_second : (model (poles a b)).RegularInCharts L (second ha b) :=
  regular_linear (second ha b) a b (fun _ => rfl)

def toSquare (x : Space (poles a b)) : Plane := ⟨first b x,second ha b x⟩

theorem regular : (model (poles a b)).RegularInCharts M (toSquare ha b) :=
  (regular_first b).segreMk (regular_second ha b)

theorem injective : Injective (toSquare ha b) := fun _ _ he =>
  coord_injective (congrArg (fun u : Plane => coord u.fst) he)

def curve := (regular ha b).imageClosure (whole (Space (poles a b)))

theorem dim_curve : sdim (curve ha b) = 1 := by
  rw [curve,(regular ha b).sdim_imageClosure_eq_of_injOn _ (injective ha b).injOn,sdim_whole]

theorem mem_curve (x : Plane) : x ∈ (curve ha b : Set Plane) ↔ coord x.snd = a*coord x.fst+b := by
  let p : Poly := MvPolynomial.X 1 - (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b)
  have hp (x : Plane) : x ∈ zeros p ↔ coord x.snd = a*coord x.fst+b := by
    simp [zeros,p,coords,sub_eq_zero]
  constructor
  · intro hx
    apply (hp x).mp
    have he : toSquare ha b '' univ ⊆ zeros p := by
      rintro _ ⟨t,_,rfl⟩
      exact (hp _).mpr rfl
    exact closure_minimal he (closed_zeros p) hx
  intro he
  have hn : coord x.fst ∉ poles a b := by
    simp only [poles,Finset.mem_union,Parameter.mem_branches ha,← he,not_or]
    exact ⟨coord_notMem x.fst,by simpa [twice] using coord_notMem x.snd⟩
  exact subset_closure ⟨of _ hn,mem_univ _,ProjectiveModel.Product.ext (coord_injective rfl) (coord_injective he.symm)⟩

theorem defined_curve (h₁ : IsAlgebraic ℚ a) (h₂ : IsAlgebraic ℚ b) :
    Chow.DefinedOverAlgebraics M.chow (curve ha b : Set Plane) := by
  apply stable_plane.defined_of_mapsTo (curve ha b).isClosed
  intro σ x hx
  have he := (mem_curve ha b x).mp hx
  apply (mem_curve ha b _).mpr
  change coords (stable_plane.act σ x) 1 = a * coords (stable_plane.act σ x) 0 + b
  rw [coords_act]
  change σ (coord x.snd) = a*σ (coord x.fst)+b
  rw [he,map_add,map_mul,σ.fix h₁,σ.fix h₂]

def left := parameter (regular_first (a := a) b)
def right := parameter (regular_second ha b)
def system := (left (a := a) b).variation.directSum (right ha b).variation rfl

theorem pullback_eq : PeriodSquare.pair.pullback (regular ha b) = system ha b := rfl

theorem ranks (hn : ¬ (a = 1 ∧ b = 0 ∨ a = -1 ∧ b = 1)) (x : Space (poles a b)) :
    (system ha b).monodromyDimension x = 6 ∧ PeriodSquare.pair.data.p (curve ha b) = 1 ∧
      PeriodSquare.pair.data.a (curve ha b) = 2 := by
  have hl (x : Space (poles a b)) : (left b).f x = 1*coord x+0 := by simp [left,parameter,first]
  have hr (x : Space (poles a b)) : (right ha b).f x = a*coord x+b := rfl
  have he : Parameter.branches 1 0 ≠ Parameter.branches a b := by
    simpa only [ne_eq,Parameter.branches_eq_iff one_ne_zero ha,sub_zero] using hn
  have ht := Parameter.ranks_of_distinct_branches one_ne_zero hl ha hr he x
  rw [curve,← PeriodSquare.pair.pullback_period (regular ha b) smooth_plane,
    ← (PeriodSquare.pair.pullback_ranks (regular ha b) smooth_plane _).2,pullback_eq]
  exact ht

end
end ZilberPink.Legendre.PeriodSquare.AffineGraph
