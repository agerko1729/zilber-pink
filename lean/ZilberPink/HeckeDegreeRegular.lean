import ZilberPink.HeckeDegreePoint
import ZilberPink.BBTLegendreTarget
import ZilberPink.ArithmeticSpreadDimension
import ZilberPink.PGAmbientGraph
import ZilberPink.EllipticFactorDomain

/-!
# Arithmetic regular families of Legendre parameters

At an arithmetic generic point all algebraic parameter values are
fixed on the component. Rational period matches hold there on an
entire arithmetic correspondence.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates Set AffineLine Factors
noncomputable section

variable {X I : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {f : I → X → Space twice}
local notation "ι" => algebraMap (algebraicClosure ℚ ℂ) ℂ

theorem coord_act {F : Finset ℂ} (h : (model F).StableOverAlgebraics) (σ : ArithmeticAut) (x : Space F) :
    coord (h.act σ x) = σ (coord x) := by
  simpa using congrFun (h.chart_act σ (x:=x) (j:=0) (by simp)).2 1

private theorem regular_of : (model twice).RegularInCharts JTarget (fun x => of (coord x) (by simp)) := by
  intro x
  refine ⟨univ,0,0,MvPolynomial.X,fun _ => 1,isOpen_univ,mem_univ _,fun y _ => ?_⟩
  refine ⟨one_ne_zero,one_ne_zero,fun j => ?_⟩
  simp [JTarget]

theorem scalarEquations_of_regular (hM : M.StableOverAlgebraics) {g : X → Space ∅}
    (hg : M.RegularInCharts JTarget g) (he : ∀ σ x, coord (g (hM.act σ x)) = σ (coord (g x))) :
    M.ScalarEquations (fun x => coord (g x)) ι := by
  apply ProjectiveModel.scalarEquations_of_definedOverAlgebraics
  let h := M.stableOverAlgebraics_segre JTarget hM AffineLine.stable
  apply h.defined_of_mapsTo
  · have hh := (hg.comp (M.regular_fst JTarget)).isClosed_equalizer (M.regular_snd JTarget)
    have eq : M.scalarGraph (fun x => coord (g x)) = {x : M.Product JTarget | g x.fst = x.snd} := by
      ext x
      exact coord_injective.eq_iff
    rw [eq]
    exact hh
  intro σ y hy
  change coord (g (h.act σ y).fst) = coord (h.act σ y).snd
  rw [M.act_segre JTarget hM AffineLine.stable]
  change coord (g (hM.act σ y.fst)) = coord (AffineLine.stable.act σ y.snd)
  rw [he,coord_act]
  exact congrArg σ hy

structure ArithmeticParameters (hM : M.StableOverAlgebraics) (f : I → X → Space twice) : Prop where
  regular : ∀ i, M.RegularInCharts (model twice) (f i)
  equivariant : ∀ i σ x, values f (hM.act σ x) i = σ (values f x i)

namespace ArithmeticParameters

variable {hM : M.StableOverAlgebraics} (h : ArithmeticParameters hM f)
include h

theorem equations (i : I) : M.ScalarEquations (fun x => values f x i) ι :=
  scalarEquations_of_regular hM (regular_of.comp (h.regular i)) (h.equivariant i)

theorem j_equations (i : I) : M.ScalarEquations (fun x => jInvariant (values f x i)) ι := by
  apply scalarEquations_of_regular hM (regular_jMap.comp (h.regular i))
  intro σ x
  change jInvariant (values f (hM.act σ x) i) = σ (jInvariant (values f x i))
  rw [h.equivariant]
  exact (map_jInvariant σ.toRingEquiv _).symm

variable {Y : Subvariety X} {x : X} (hx : (Y : Set X) ⊆ M.arithmeticClosure {x})
include hx

theorem fixed {i : I} (hi : IsAlgebraic ℚ (values f x i)) :
    ∀ y ∈ (Y : Set X), values f y i = values f x i := by
  let S := {y | f i y = f i x}
  have hc : IsClosed S := (h.regular i).isClosed_equalizer (M.regular_const (model twice) (f i x))
  have ha : Chow.DefinedOverAlgebraics M.chow S := hM.defined_of_mapsTo hc (by
    intro σ y hy
    apply coord_injective
    change values f (hM.act σ y) i = values f x i
    rw [h.equivariant,show values f y i = values f x i from congrArg coord hy,σ.fix hi])
  have hs := hx.trans (M.arithmeticClosure_minimal ha (singleton_subset_iff.mpr (show x ∈ S from rfl)))
  exact fun y hy => congrArg coord (hs hy)

theorem pattern : Pattern f Y (values f x) := by
  refine ⟨fun i hi => h.fixed hx (exceptional_algebraic hi),fun i j he => ?_⟩
  obtain ⟨G,h₁,h₂,hr⟩ := PeriodSquare.graph_of_match (coord_notMem _) (coord_notMem _) he
  have hw : G.center = edge f i j x := ProjectiveModel.Product.ext (coord_injective h₁) (coord_injective h₂)
  have ha : Chow.DefinedOverAlgebraics M.chow (edge f i j ⁻¹' G.hull) := by
    apply hM.defined_of_mapsTo (G.closed_hull.preimage ((h.regular i).segreMk (h.regular j)).continuous)
    intro σ y hy
    have eq : edge f i j (hM.act σ y) = PeriodSquare.stable_plane.act σ (edge f i j y) := by
      have hh := PeriodSquare.coords_act σ (edge f i j y)
      exact ProjectiveModel.Product.ext
        (coord_injective ((h.equivariant i σ y).trans (congrFun hh 0).symm))
        (coord_injective ((h.equivariant j σ y).trans (congrFun hh 1).symm))
    change edge f i j (hM.act σ y) ∈ G.hull
    rw [eq,← PeriodSquare.stable_plane.image_eq_of_definedOverAlgebraics (G.definedOverAlgebraics hr) σ]
    exact mem_image_of_mem _ hy
  have hk : edge f i j x ∈ G.hull := hw ▸ G.mem_hull
  exact ⟨G,hr,hx.trans (M.arithmeticClosure_minimal ha (singleton_subset_iff.mpr hk))⟩

end ArithmeticParameters
end
end ZilberPink.Legendre.IsogenyHeight
