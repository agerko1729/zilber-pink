import ZilberPink.HeckeSurfaceGeneric
import ZilberPink.DisjointCuspSystems

/-!
# Curves with geometrically generic projections of modular invariants

The hypotheses are on the invariant values, so the original base
can be of arbitrary dimension and the local elliptic periods
need not be expressed by Legendre parameters on that base.
-/

namespace ZilberPink.Legendre.DisjointCusp

open Set Function Coordinates Factors ModelObj AffineLine TriangleCusp
noncomputable section

def ordinary_decomposition (k : ℕ) : Parameters (joint k) (values (origin.slot line k)) where
  avoids _ _ := coord_notMem _
  factors x := ((standardParameters.power origin line k).factors x).reindex (fun i => (i,0))
    (by rintro ⟨i,j⟩;exact ⟨i,Prod.ext rfl (Subsingleton.elim ..)⟩) (fun _ => rfl)

variable {k : ℕ}

def GeometricTriples (C : Subvariety (target k).X) : Prop :=
  ∀ e : Fin 3 → Fin k, Injective e → ∃ D : Subvariety (target 3).X, sdim D ≤ 1 ∧
    (sdim D = 1 → ¬ Chow.DefinedOverAlgebraics (target 3).M.chow (D : Set (target 3).X)) ∧
    ∀ u, into u ∈ (C : Set (target k).X) → into (u ∘ e) ∈ (D : Set (target 3).X)

theorem injective_of_full_projection {l : ℕ} {Y : Subvariety (power k).X} {e : Fin l → Fin k}
    (ha : (joint l).V.data.a ((projection_regular e).imageClosure Y) = l) : Injective e := by
  let Z := (projection_regular e).imageClosure Y
  obtain ⟨x,hx,hf⟩ := free_of_full ha
  intro i j hij
  by_contra hn
  have hh : (Z : Set (power l).X) ⊆ {y | origin.slot line l i y = origin.slot line l j y} := by
    apply closure_minimal _ ((origin.slot_regular line l i).isClosed_equalizer (origin.slot_regular line l j))
    rintro _ ⟨y,_,rfl⟩
    apply coord_injective
    change values (origin.slot line l) (projection e y) i = values (origin.slot line l) (projection e y) j
    rw [projection_values,comp_apply,comp_apply,hij]
  apply hf.2 i j hn
  rw [show values (origin.slot line l) x i = values (origin.slot line l) x j from congrArg coord (hh hx)]
  exact Related.refl _

variable {C : Subvariety (target k).X} {Y : Subvariety (power k).X}

theorem GeometricTriples.parameters (h : GeometricTriples C)
    (hy : (Y : Set (power k).X) ⊆ invariants k ⁻¹' (C : Set (target k).X)) :
    NonarithmeticTriples (origin.slot_regular line k) Y := by
  intro e Z ha hd he
  obtain ⟨D,hD,hn,ht⟩ := h e (injective_of_full_projection (e:=e) (Y:=Y) ha)
  have hc : (Z : Set (power 3).X) ⊆ invariants 3 ⁻¹' (D : Set (target 3).X) := by
    apply closure_minimal _ (D.isClosed.preimage (regular_invariants 3).continuous)
    rintro _ ⟨x,hx,rfl⟩
    change into (js (origin.slot line 3) (projection e x)) ∈ (D : Set (target 3).X)
    have hp : js (origin.slot line 3) (projection e x) = js (origin.slot line k) x ∘ e :=
      funext fun i => congrArg jInvariant (congrFun (projection_values e x) i)
    rw [hp]
    exact ht _ (hy hx)
  let g := regular_invariants 3
  have hh : g.imageClosure Z ≤ D := closure_minimal (image_subset_iff.mpr hc) D.isClosed
  have hl := g.dimension_of_finite_fiberIn Z (fun x => (finite_invariants 3 x).subset inter_subset_right)
  have hr : g.imageClosure Z = D := by
    by_contra h'
    have hu := sdim_strictMono (target 3).smooth.1 (lt_of_le_of_ne hh h')
    omega
  rw [hr,hd] at hl
  exact hn hl (hr ▸ g.imageClosure_defined (stable 3) (stable_target 3) (invariants_equivariant 3) he)

theorem GeometricTriples.finite_over (h : GeometricTriples C) (hd : sdim C ≤ 1)
    (hy : (Y : Set (power k).X) ⊆ invariants k ⁻¹' (C : Set (target k).X)) :
    (optima (joint k).V.data.e (inside (Y : Set (power k).X))).Finite := by
  let g := regular_invariants k
  have hY : g.imageClosure Y ≤ C := closure_minimal (image_subset_iff.mpr hy) C.isClosed
  have hh := (sdim_strictMono (target k).smooth.1).monotone hY
  rw [g.dimension_of_finite_fiberIn Y (fun x => (finite_invariants k x).subset inter_subset_right)] at hh
  exact finite_curve_of_nonarithmetic_triples _ (ordinary_decomposition k) (hh.trans hd) (h.parameters hy)

variable {S : ModelObj} {r : ℕ} {V : Variation S.M r}

theorem GeometricTriples.zilberPink (h : GeometricTriples C) (hd : sdim C ≤ 1) (U : Fin k → UpperCharts S.M)
    (hr : ∀ x, V.pointOrbitRank x = (classes (fun i => (U i).value x x)).ncard)
    (hc : ∀ x, jValues U x ∈ (C : Set (target k).X)) : Variation.PullbackZilberPink (A:=S) V :=
  V.pullbackZilberPink_iff.mpr (fun _ hA => finite_modular_input U hr hA (fun x _ => hc x)
    (fun x _ => (V.domain_isGreatest (whole S.X)).2 ⟨x,mem_univ _,rfl⟩) (fun _ hy _ => h.finite_over hd hy))

theorem GeometricTriples.system (h : GeometricTriples C) (hd : sdim C ≤ 1) (U : Fin k → UpperCharts S.M)
    (hc : ∀ x, jValues U x ∈ (C : Set (target k).X)) : Variation.PullbackZilberPink (A:=S) (system U).V :=
  h.zilberPink hd U (system_rank U) hc

end
end ZilberPink.Legendre.DisjointCusp
