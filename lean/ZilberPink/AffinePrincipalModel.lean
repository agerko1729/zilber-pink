import ZilberPink.MultisectionExtension
import ZilberPink.ParameterAffineModel

/-!
# The smooth Zariski model and analytic topology of a hypersurface complement
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace AffinePrincipal

open PrimeChart MvPolynomial
variable {d : ℕ} (p : Pol d)

abbrev E (d : ℕ) := Ambient.target d
abbrev region : Set (Vec d) := {v | eval v p ≠ 0}
abbrev part : Set (E d).X := (Energy.Characters.Equation.Principal.test p)ᶜ

theorem open_part : IsOpen (part p) := (Energy.Characters.Equation.Principal.closed_test p).isOpen_compl

def into (v : region p) : part p := ⟨Ambient.embed v.val,by
  intro he
  obtain ⟨h,hc⟩ := Ambient.chart_embed v.val
  have hv := he h
  rw [hc,Fin.tail_cons] at hv
  exact v.property hv⟩

theorem nonempty_part (hp : p ≠ 0) : (part p).Nonempty := by
  have hv : ∃ v : Vec d, eval v p ≠ 0 := by
    by_contra! h
    exact hp (MvPolynomial.funext (fun v => (h v).trans (map_zero _).symm))
  obtain ⟨v,hv⟩ := hv
  exact ⟨_,(into p ⟨v,hv⟩).property⟩

abbrev model : ProjectiveModel (part p) (d+1) := (E d).M.restrictOpen (open_part p)
def obj (hp : p ≠ 0) : ModelObj :=
  letI := (E d).irreducible_openPart (open_part p) (nonempty_part p hp)
  (E d).openPart (open_part p)

theorem chart_into (v : region p) : (model p).chart 0 (into p v) = Fin.cons 1 v.val :=
  (Ambient.chart_embed v.val).2

theorem nonzero (x : part p) : (model p).rep x 0 ≠ 0 :=
  fun h => x.property (fun h' => (h' h).elim)

def back (x : part p) : region p :=
  ⟨Fin.tail ((model p).chart 0 x),fun h => x.property (fun _ => h)⟩

@[simp] theorem back_into (v : region p) : back p (into p v) = v := by
  apply Subtype.ext
  simp only [back,chart_into,Fin.tail_cons]

@[simp] theorem into_back (x : part p) : into p (back p x) = x := by
  apply (model p).eq_of_chart_eq (nonzero p _) (nonzero p x)
  rw [chart_into]
  have he : (model p).chart 0 x 0 = 1 := div_self (nonzero p x)
  exact he ▸ Fin.cons_self_tail ((model p).chart 0 x)

def points : region p ≃ₜ (model p).Points where
  toFun := (model p).point ∘ into p
  invFun := back p ∘ (model p).value
  left_inv := back_into p
  right_inv x := congrArg (model p).point (into_back p ((model p).value x))
  continuous_toFun := by
    apply ((E d).M.sameCoordinates_restrictOpen (open_part p)).isEmbedding_points.isInducing.continuous_iff.mpr
    exact Ambient.continuous_embed.comp continuous_subtype_val
  continuous_invFun := by
    have h : Continuous (fun x : (model p).Points => (model p).chart 0 ((model p).value x)) :=
      continuous_iff_continuousAt.mpr fun x => (model p).continuousAt_chart (nonzero p _)
    exact (continuous_pi fun i : Fin d => (continuous_apply i.succ).comp h).subtype_mk _

end AffinePrincipal
end
end ZilberPink.Coordinates
