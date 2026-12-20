import ZilberPink.TriangleCuspPoints
import ZilberPink.EllipticModularConclusion
import ZilberPink.AffinePrincipalArithmetic

/-!
# Lifting nonarithmetic curves of classical modular invariants
-/

namespace ZilberPink.Legendre.TriangleCusp

open Set Coordinates ModelObj AffineLine Factors
noncomputable section

abbrev power (k : ℕ) := origin.power line k
abbrev joint (k : ℕ) := origin.joint line standard k

theorem stable_target (k : ℕ) : (target k).M.StableOverAlgebraics := by
  refine AffinePrincipal.stable 1 ?_ one_ne_zero
  intro i
  rw [MvPolynomial.coeff_one]
  split_ifs
  · exact isAlgebraic_one
  exact isAlgebraic_zero

theorem into_equivariant {k : ℕ} (σ : ArithmeticAut) (u : Vec k) :
    into (σ ∘ u) = (stable_target k).act σ (into u) := by
  let N := (target k).M
  let i : Fin (target k).n := (0 : Fin (k+1))
  have hz (y : (target k).X) : N.rep y i ≠ 0 := AffinePrincipal.nonzero _ _
  have h (v : Vec k) : N.chart i (into v) = Fin.cons 1 v := AffinePrincipal.chart_into _ _
  refine N.eq_of_chart_eq (hz _) (hz _) ?_
  rw [((stable_target k).chart_act σ (hz (into u))).2,h,h]
  funext j
  refine Fin.cases ?_ (fun _ => ?_) j
  · exact (map_one σ).symm
  rfl

variable (k : ℕ)

def invariants : (power k).X → (target k).X := into ∘ js (origin.slot line k)

theorem regular_invariants : (power k).M.RegularInCharts (target k).M (invariants k) :=
  regular_js (origin.slot_regular line k)

theorem invariants_equivariant (σ : ArithmeticAut) (x : (power k).X) :
    invariants k ((origin.power_stable line origin_stable stable_line k).act σ x) =
      (stable_target k).act σ (invariants k x) := by
  unfold invariants
  simp only [Function.comp_apply,←into_equivariant]
  congr 1
  funext i
  have h := congrFun (external_act origin line origin_stable stable_line values_axis_act k σ x) (i,0)
  change coord _ = σ (coord (origin.slot line k i x)) at h
  exact (congrArg jInvariant h).trans (map_jInvariant σ.toRingEquiv _).symm

theorem finite_invariants (y : (target k).X) : ((invariants k) ⁻¹' {y}).Finite := by
  let b := (AffinePrincipal.back 1 y).val
  have h {x : (power k).X} (hx : invariants k x = y) : js (origin.slot line k) x = b := by
    unfold b
    rw [←hx,invariants,Function.comp_apply,into,AffinePrincipal.back_into]
  have hi : Function.Injective (values (origin.slot line k)) := by
    intro x z he
    exact origin.power_ext line (Subsingleton.elim ..) (fun j => coord_injective (congrFun he j))
  apply ((Set.Finite.pi' (fun i => finite_jInvariant_fiber (b i))).preimage hi.injOn).subset
  intro x hx i
  have hp : coord (origin.slot line k i x) ≠ 0 ∧ coord (origin.slot line k i x) ≠ 1 := by
    simpa [twice] using coord_notMem (origin.slot line k i x)
  exact ⟨hp.1,hp.2,congrFun (h hx) i⟩

theorem rank_ordinary (x : (power k).X) :
    (joint k).V.pointOrbitRank x = (parameterClasses (values (origin.slot line k) x)).ncard := by
  rw [(standardParameters.power origin line k).rank]
  let u := values (origin.slot line k) x
  let g : Fin k × Fin 1 → Fin k := Prod.fst
  let f : Fin k → Fin k × Fin 1 := fun i => (i,0)
  obtain ⟨m,_,hm,_⟩ := exists_relative_representatives u g
  obtain ⟨n,_,hn,_⟩ := exists_relative_representatives (u ∘ g) f
  change n + (parameterClasses u).ncard ≤ (parameterClasses (u ∘ g)).ncard at hn
  change ((parameterClasses (u ∘ g)).ncard : ℤ) = (parameterClasses u).ncard
  omega

variable {k} {Y : Subvariety (power k).X} {C : Subvariety (target k).X}

theorem finite_over_curve (hn : ¬ Chow.DefinedOverAlgebraics (target k).M.chow (C : Set (target k).X))
    (hd : sdim C ≤ 1) (hy : ∀ x ∈ (Y : Set (power k).X), invariants k x ∈ (C : Set (target k).X))
    (ha : (joint k).V.data.a Y ≤ 3) :
    (optima (joint k).V.data.e (inside (Y : Set (power k).X))).Finite := by
  let h := regular_invariants k
  have hY : h.imageClosure Y ≤ C := closure_minimal (image_subset_iff.mpr hy) C.isClosed
  by_cases he : h.imageClosure Y = C
  · refine ordinary_finite_nonarithmetic_le_three k Y (fun h' => hn ?_) ha
    rw [←he]
    exact h.imageClosure_defined (origin.power_stable line origin_stable stable_line k)
      (stable_target k) (invariants_equivariant k) h'
  have hl := sdim_strictMono (target k).smooth.1 (lt_of_le_of_ne hY he)
  rw [h.dimension_of_finite_fiberIn Y (fun x => (finite_invariants k x).subset inter_subset_right)] at hl
  refine (finite_singleton Y).subset fun Z hZ => ?_
  by_contra hn
  have ht := sdim_strictMono (power k).smooth.1 (lt_of_le_of_ne (show Z ≤ Y from hZ.1) hn)
  have hp : 0 ≤ sdim Z := Int.natCast_nonneg _
  omega

end
end ZilberPink.Legendre.TriangleCusp
