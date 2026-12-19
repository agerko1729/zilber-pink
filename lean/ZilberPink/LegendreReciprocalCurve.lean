import ZilberPink.LegendreReciprocalParameter

/-!
# An arithmetic graph in the elliptic square and its rank-four variation
-/

namespace ZilberPink.Legendre.Reciprocal

open Set Function Coordinates AffineLine PeriodSquare
noncomputable section

def first (x : Line) : Space twice :=
  of (coord x) (by simpa [twice] using And.intro (avoids (coord_notMem x)).1 (avoids (coord_notMem x)).2.1)

def forward (x : Line) : Line := of (F (coord x)) (F_mem (coord_notMem x))
def reverse (x : Line) : Line := of (G (coord x)) (G_mem (coord_notMem x))

private theorem regular_ratio {P : Finset ℂ} (f : Line → Space P) (a b c d : ℂ)
    (hn : ∀ t : Line, c*coord t+d ≠ 0) (he : ∀ t : Line, coord (f t) = (a*coord t+b)/(c*coord t+d)) :
    base.M.RegularInCharts (model P) f := by
  intro x
  let p (u v : ℂ) : MvPolynomial (Fin 2) ℂ := MvPolynomial.C u * MvPolynomial.X 1 + MvPolynomial.C v
  refine ⟨univ,0,0,![1,p a b],![1,p c d],isOpen_univ,mem_univ _,fun y _ => ?_⟩
  refine ⟨one_ne_zero,one_ne_zero,fun j => ?_⟩
  fin_cases j
  · simp [base]
  simpa [base,p] using And.intro (hn y) (he y)

theorem regular_first : base.M.RegularInCharts L first :=
  regular_ratio first 1 0 0 1 (by simp) (by simp [first])

theorem regular_forward : base.M.RegularInCharts base.M forward :=
  regular_ratio forward 2 (-1) 1 1 (fun t => by simpa using denom_F (coord_notMem t))
    (by simp [forward,F,sub_eq_add_neg])

theorem regular_reverse : base.M.RegularInCharts base.M reverse :=
  regular_ratio reverse 1 1 (-1) 2 (fun t => by simpa [sub_eq_add_neg,add_comm] using denom_G (coord_notMem t))
    (by simp [reverse,G,sub_eq_add_neg,add_comm])

def toSquare (x : Line) : Plane := ⟨first x,first (forward x)⟩

theorem regular : base.M.RegularInCharts M toSquare :=
  regular_first.segreMk (regular_first.comp regular_forward)

theorem injective : Injective toSquare := fun _ _ he =>
  coord_injective (congrArg (fun u : Plane => coord u.fst) he)

def curve := regular.imageClosure (whole Line)

theorem dim_curve : sdim curve = 1 := by
  rw [curve,regular.sdim_imageClosure_eq_of_injOn _ injective.injOn]
  exact sdim_whole _

private theorem not_pole {x y : ℂ} (hx : x ∉ twice) (hy : y ∉ twice)
    (he : y*(x+1) = 2*x-1) : x ∉ poles := by
  intro hn
  simp only [poles,Finset.mem_insert,Finset.mem_singleton] at hn
  rcases hn with h | h | h | h | h
  · simp [twice,h] at hx
  · simp [twice,h] at hx
  · norm_num [h] at he
  · rw [h] at he
    have ht : y = 0 := by linear_combination 2*he/3
    simp [twice,ht] at hy
  rw [h] at he
  have ht : y = 1 := by linear_combination he/3
  simp [twice,ht] at hy

theorem graph_range : range toSquare = {x | coord x.snd * (coord x.fst+1) = 2*coord x.fst-1} := by
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact div_mul_cancel₀ _ (denom_F (coord_notMem t))
  intro he
  have hn := not_pole (coord_notMem x.fst) (coord_notMem x.snd) he
  exact ⟨of _ hn,ProjectiveModel.Product.ext (coord_injective rfl)
    (coord_injective ((div_eq_iff (denom_F hn)).mpr he.symm))⟩

theorem curve_eq_range : (curve : Set Plane) = range toSquare := by
  let p : Poly := MvPolynomial.X 1 * (MvPolynomial.X 0 + 1) - (2*MvPolynomial.X 0-1)
  have hp : range toSquare = zeros p := by
    rw [graph_range]
    ext x
    simp [zeros,p,coords,sub_eq_zero]
  change closure (toSquare '' univ) = _
  rw [image_univ,hp,(closed_zeros p).closure_eq]

theorem defined_curve : Chow.DefinedOverAlgebraics M.chow (curve : Set Plane) := by
  apply stable_plane.defined_of_mapsTo curve.isClosed
  intro σ x hx
  rw [curve_eq_range,graph_range] at hx ⊢
  change coords (stable_plane.act σ x) 1 * (coords (stable_plane.act σ x) 0+1) =
    2*coords (stable_plane.act σ x) 0-1
  rw [coords_act]
  change σ (coord x.snd) * (σ (coord x.fst)+1) = 2*σ (coord x.fst)-1
  simpa only [map_sub,map_add,map_mul,map_one,map_ofNat] using congrArg σ hx

def left := parameter regular_first
def right := parameter (regular_first.comp regular_forward)
def system : Variation (model poles) 4 := left.variation.directSum right.variation rfl

theorem pullback_eq : PeriodSquare.pair.pullback regular = system := rfl

end
end ZilberPink.Legendre.Reciprocal
