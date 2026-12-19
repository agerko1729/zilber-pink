import ZilberPink.LegendreAutCurve
import ZilberPink.LegendreAlgebraicity
import ZilberPink.ADCCountable
import ZilberPink.SPArithmetic
import ZilberPink.ArithmeticLine

/-!
# Arithmetic equations for rationally matched elliptic correspondences
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

open MvPolynomial AffineLine
namespace PeriodSquare

private theorem stable_line : L.StableOverAlgebraics := by
  apply stable_of_algebraic
  intro z hz
  simp only [twice,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact isAlgebraic_zero
  · exact isAlgebraic_one

theorem stable_plane : M.StableOverAlgebraics := L.stableOverAlgebraics_segre L stable_line stable_line

private theorem act_line (σ : ArithmeticAut) (x : Space twice) :
    coord (stable_line.act σ x) = σ (coord x) := by
  have he := (stable_line.chart_act σ (x := x) (j := 0) (by simp [L])).2
  simpa [L] using congrFun he 1

theorem coords_act (σ : ArithmeticAut) (x : Plane) : coords (stable_plane.act σ x) = σ ∘ coords x := by
  rw [L.act_segre L stable_line stable_line]
  funext i
  fin_cases i <;> exact act_line σ _

namespace Graph

variable (G : Graph)

theorem image_hull (H : Graph) (σ : ArithmeticAut)
    (h : ∀ p, G.Vanishes p ↔ H.Vanishes (p.map σ.toRingHom)) :
    stable_plane.act σ '' G.hull = H.hull := by
  have he (x : Plane) (p : Poly) : stable_plane.act σ x ∈ zeros (p.map σ.toRingHom) ↔ x ∈ zeros p := by
    change eval (coords (stable_plane.act σ x)) (p.map σ.toRingHom) = 0 ↔ eval (coords x) p = 0
    have ht : eval (σ ∘ coords x) (p.map σ.toRingHom) = σ (eval (coords x) p) :=
      (MvPolynomial.map_eval σ.toRingHom (coords x) p).symm
    rw [coords_act,ht]
    exact map_eq_zero σ
  apply subset_antisymm
  · rintro _ ⟨x,hx,rfl⟩ q hq
    obtain ⟨p,rfl⟩ := map_surjective σ.toRingHom σ.surjective q
    exact (he x p).mpr (hx p ((h p).mpr hq))
  rintro y hy
  obtain ⟨x,rfl⟩ := (stable_plane.act σ).surjective y
  exact ⟨x,fun p hp => (he x p).mp (hy _ ((h p).mp hp)),rfl⟩

theorem definedOverAlgebraics (hr : G.Rational) : Chow.DefinedOverAlgebraics M.chow G.hull := by
  apply stable_plane.definedOverAlgebraics_of_countable_orbit G.closed_hull
  apply (countable_smallSpecial.image (fun Z => (Z : Set Plane))).mono
  rintro _ ⟨σ,rfl⟩
  obtain ⟨H,_,_,hh,_,he⟩ := G.conjugate_rational hr σ.toRingEquiv
  exact ⟨H.variety,(H.dimension_special hh).2,(G.image_hull H σ he).symm⟩

theorem algebraic_of_mem_hull (hr : G.Rational) {x : Plane} (hx : x ∈ G.hull)
    {i : Fin 2} (hi : IsAlgebraic ℚ (coords x i)) (j : Fin 2) : IsAlgebraic ℚ (coords x j) := by
  have he := stable_plane.image_eq_of_definedOverAlgebraics (G.definedOverAlgebraics hr)
  apply algebraic_of_countable_orbit
  apply ((G.finite_slice hr i (coords x i)).image (fun z => coords z j)).countable.mono
  rintro _ ⟨σ,rfl⟩
  exact ⟨stable_plane.act σ x,⟨(he σ).subset ⟨x,hx,rfl⟩,(congrFun (coords_act σ x) i).trans (σ.fix hi)⟩,
    congrFun (coords_act σ x) j⟩

theorem algebraic_iff (hr : G.Rational) : IsAlgebraic ℚ G.x ↔ IsAlgebraic ℚ (G.y 0) :=
  ⟨fun h => G.algebraic_of_mem_hull hr G.mem_hull (i := 0) h 1,
   fun h => G.algebraic_of_mem_hull hr G.mem_hull (i := 1) h 0⟩

end Graph
end PeriodSquare
end
end ZilberPink.Legendre
