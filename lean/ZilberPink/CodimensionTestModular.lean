import ZilberPink.CodimensionTestVertical
import ZilberPink.CodimensionTestArithmetic

/-!
# Independent modular inputs for the arithmetic codimension test
-/

namespace ZilberPink.Legendre.HeckeDivisor

open Set Function Coordinates ModelObj Factors DisjointCusp AffineLine TriangleCusp
noncomputable section
variable {k d : ℕ}

private theorem free_selection (u : Vec k) :
    ∃ l ≤ k, (parameterClasses u).ncard = l ∧ ∃ e : Fin l → Fin k, Free (u ∘ e) := by
  classical
  let C := parameterClasses u
  choose f hf he using (show ∀ t : C, ∃ i, u i ∉ exceptional ∧
    {j | PeriodMatch (u i) (u j)} = t.val from fun t => t.property)
  have hu : Free (u ∘ f) := ⟨hf,fun i j hij hm => hij (Subtype.ext
    ((he i).symm.trans (((same_class_iff (periods u) _ _).mpr hm).trans (he j))))⟩
  have hk := parameterClasses_le u
  rw [Nat.card_fin] at hk
  let g := (Finite.equivFin C).symm
  have he : Nat.card C = (parameterClasses u).ncard := Nat.card_coe_set_eq _
  exact ⟨Nat.card C,he.le.trans hk,he.symm,f ∘ g,hu.restrict g.injective⟩

theorem independent_projection (Y : Subvariety (power k).X) :
    ∃ l ≤ k, ∃ e : Fin l → Fin k, (joint k).V.data.a Y = l ∧
      (joint l).V.data.a ((projection_regular e).imageClosure Y) = l ∧
      ∀ Z ≤ Y, sdim ((projection_regular e).imageClosure Z) = sdim Z ∧
        (joint l).V.data.e ((projection_regular e).imageClosure Z) ≤ (joint k).V.data.e Z := by
  let hf := origin.slot_regular line k
  let P := ordinary_decomposition k
  have hi : Injective (values (origin.slot line k)) :=
    fun _ _ h => origin.power_ext line (Subsingleton.elim ..) (fun i => coord_injective (congrFun h i))
  obtain ⟨x,hx,hp,hr⟩ := P.domain_pattern hf Y
  obtain ⟨l,hl,ht,e,he⟩ := free_selection (values (origin.slot line k) x)
  have hi' : Injective (fun x => (projection e x,values (origin.slot line k) x)) :=
    fun _ _ h => hi (congrArg Prod.snd h)
  have hu (x : (power k).X) (i : Fin l) : origin.slot line k (e i) x = origin.slot line l i (projection e x) :=
    coord_injective (congrFun (projection_values e x).symm i)
  refine ⟨l,hl,e,by rw [hr,ht],select_full Y hf e ⟨x,hx,he⟩,fun Z hz => ?_⟩
  have hp' : Pattern (origin.slot line k) Z (values (origin.slot line k) x) := by
    refine ⟨fun i h y hy => hp.fixed i h y (hz hy),fun i j h => ?_⟩
    obtain ⟨G,hG,h⟩ := hp.curve i j h
    exact ⟨G,hG,fun y hy => h y (hz hy)⟩
  have ht' := hp'.projection_dimension (projection_regular e) hf hi' e hu
  rw [he.rank,Nat.card_fin,ht] at ht'
  have hd := (projection_regular e).sdim_imageClosure_le Z
  exact ⟨by omega,Parameters.projection_defect (projection_regular e) hf hi' e hu P (ordinary_decomposition l) Z⟩

def ArithmeticTest (d : ℕ) : Prop :=
  ∀ k, 3 ≤ k → k ≤ 2 * (d+1) → ∀ Y : Subvariety (power k).X,
    Chow.DefinedOverAlgebraics (power k).M.chow (Y : Set (power k).X) → (joint k).V.data.a Y = k →
      CodimensionTest.ArithmeticBound (joint k).V Y d

theorem ArithmeticTest.bound (h : ArithmeticTest d) (hk : k ≤ 2 * (d+1)) (Y : Subvariety (power k).X) :
    CodimensionTest.Bound (joint k).V d Y := by
  by_cases hh : (joint k).V.data.a Y ≤ 2
  · obtain ⟨D,hD,hn,he⟩ := Variation.boundsDrops_of_finite
      ((ordinary_decomposition k).finite_optima_of_domain_le_two (origin.slot_regular line k) hh)
    exact ⟨D,hD,hn.not_ge,fun Z hZ _ ht => he Z hZ ht⟩
  obtain ⟨l,hl,e,ha,ha',hproj⟩ := independent_projection Y
  let f := projection_regular e
  let U := (joint l).V
  let C := f.imageClosure Y
  have hs : U.ArithmeticSpecials := standard_power_arithmeticSpecials origin l origin_stable
  have hr : U.data.a ((stable l).envelope C) = l := (hs.domain_envelope _ C).trans ha'
  obtain ⟨D,hD,hn,he⟩ := CodimensionTest.of_envelope (stable l) hs
    (h l (by omega) (hl.trans hk) _ ((stable l).envelope_defined C) hr)
  have hi : ¬ (Y : Set (power k).X) ⊆ projection e ⁻¹' D := fun ht => hn (closure_minimal (image_subset_iff.mpr ht) hD)
  refine ⟨_,hD.preimage f.continuous,hi,fun Z hz hd ht x hx => ?_⟩
  have hy : U.data.e C = (joint k).V.data.e Y := by
    rw [Variation.source_defect_sdim,Variation.source_defect_sdim,ha',ha,(hproj Y le_rfl).1]
  have hu : sdim C ≤ sdim (f.imageClosure Z) + d := by rwa [(hproj Y le_rfl).1,(hproj Z hz).1]
  exact he _ (closure_mono (image_mono hz)) hu ((hproj Z hz).2.trans_lt (ht.trans_eq hy.symm))
    (subset_closure ⟨x,hx,rfl⟩)

theorem pointEllipticThrough_iff_arithmetic (d : ℕ) : PointEllipticThrough d ↔ ArithmeticTest d := by
  rw [pointEllipticThrough_iff]
  constructor
  · intro h k _ _ Y _ _
    exact (CodimensionTest.bounds_of_inputs (h.powers origin k) Y).arithmetic
  exact fun h => CodimensionTest.inputs_iff_bounds.mpr (fun Y => h.bound le_rfl Y)

end
end ZilberPink.Legendre.HeckeDivisor
