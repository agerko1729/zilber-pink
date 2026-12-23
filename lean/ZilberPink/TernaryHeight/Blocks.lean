import ZilberPink.Recenter.Conic
import ZilberPink.Recenter.Joint

/-!
# Rational isotropy and splitting of the moving adjoint
-/

/-!
## Isotropy from unipotents

On a principal affine open a moving curve through the reference point
reduces the neat case to unipotent generation on a punctured line.
-/

namespace ZilberPink.Coordinates.TernaryHeight
open Fuchsian.SpinSquare
noncomputable section

theorem isotropic_of_generators {A : ModelObj} {V : Variation A.M 3} {z : A.X}
    (hp : 0 < V.data.p (whole A.X)) (hu : V.UnipotentGenerators z) :
    Isotropic (V.Q z) := by
  obtain ⟨G, hG, hg⟩ := hu
  by_contra hn
  have h : V.monodromyGroup z ≤ ⊥ := by
    rw [← hG]
    apply (Subgroup.closure_le _).mpr
    intro g hm
    have hm' : g ∈ V.monodromyGroup z := hG ▸ Subgroup.subset_closure hm
    apply RationalChange.eq_of_left_eq
    rw [RationalChange.one_l]
    by_contra hd
    apply hn
    refine isotropic_of_unipotent ?_ (hg g hm) hd
    obtain ⟨γ, rfl⟩ := hm'
    exact V.transportChange_isometry γ
  exact hp.ne' (V.period_eq_zero_of_finite_monodromy_smooth A.smooth
    ((Set.finite_singleton 1).subset h))

open AffinePrincipal FlagJets in
theorem isotropic_of_neat {d : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}
    {V : Variation (obj p hp).M 3} {z : (obj p hp).X}
    (hv : 0 < V.data.p (whole (obj p hp).X)) (hn : NeatLevel (V.monodromyGroup z)) :
    Isotropic (V.Q z) := by
  obtain ⟨N, hN⟩ := Recenter.exists_moving_arc z hv
  let o := AffineLine.of 0 (zero_notMem_punctures z N)
  let hf := regular_arcMap z N
  have hg := AffineLine.unipotentGenerators_of_neat (V.pullback hf) o (hn.pullback hf o)
  have hi := isotropic_of_generators (A := LineProduct.base (punctures z N)) hN hg
  change Isotropic (V.Q (arcMap z N o)) at hi
  rwa [arcMap_zero] at hi

end
end ZilberPink.Coordinates.TernaryHeight

/-!
## Split ternary systems representing the moving adjoint
-/

namespace ZilberPink.Coordinates.TernaryHeight
open AffinePrincipal Fuchsian.SpinSquare Fuchsian.SpinSquare.Dimension WeightedVariation
noncomputable section

/-- A moving rank-three variation of weight zero with a rational isotropic vector. -/
def Admissible {A : ModelObj} (U : WeightedVariation A.M 0) : Prop :=
  ∃ (V : Variation A.M 3) (hw : V.weight = 0), U = ⟨3, V, hw⟩ ∧
    0 < V.data.p (whole A.X) ∧ ∃ z, Isotropic (V.Q z)

variable {d r : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}
  {V : Variation (obj p hp).M r} {z : (obj p hp).X}

theorem exists_admissible_list (D : V.MonodromySplit (obj p hp).smooth z)
    (h : TernaryIdeals (A := obj p hp) D)
    (hg : D.moving.variation.UnipotentGenerators z ∨ NeatLevel (D.moving.variation.monodromyGroup z)) :
    ∃ l : List (WeightedVariation (obj p hp).M 0),
      (∀ U ∈ l, Admissible (A := obj p hp) U) ∧ (sum l).V.LocalHodgeRepresentation D.moving.variation := by
  classical
  obtain ⟨n, J, hj, ht, _⟩ := Fuchsian.FrickeIdeal.ideal_decomposition D
  choose E hE hA using fun i => ideal_subsystem (S := obj p hp) D (J i) h (hj i)
    (hg.elim (D.preserves_ideal_of_unipotent_generators (J i) (hj i)) (D.preserves_ideal_of_neat (J i) (hj i)))
  let A := fun i => Classical.choice (hA i)
  let l := (Finset.univ : Finset (Fin n)).toList.map (fun i => (A i).weighted)
  have he : (⨆ i, (E i).space) = ⊤ := by simpa only [hE] using ht
  refine ⟨l, ?_, (Variation.Subsystem.spanning_quotient (S := obj p hp) A rfl he).representation⟩
  intro U hU
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hU
  have hm : 0 < (A i).variation.data.p (whole (obj p hp).X) := by
    by_contra! hn
    have hz := D.noMonodromyInvariants.noFixedSubsystem (obj p hp).smooth _ _ (A i)
      (le_antisymm hn (Int.natCast_nonneg _))
    contradiction
  refine ⟨(A i).variation, rfl, rfl, hm, z, ?_⟩
  rcases hg with hu | hn
  · exact isotropic_of_generators (A := obj p hp) hm (hu.subsystem (A i))
  · exact isotropic_of_neat hm (hn.subsystem (A i))

end
end ZilberPink.Coordinates.TernaryHeight

/-!
## Fiberwise splittings under direct sums and pullbacks

Combining two decompositions only uses the rational projections and
sections at one point. No flatness of the individual blocks is needed.
-/

namespace ZilberPink.Fuchsian.SpinSquare.Dimension.SplitFiber

open Coordinates HodgeSum Matrix Coordinates.FlagJets.Recenter
open private sections_sum lifts from ZilberPink.Recenter.Joint
noncomputable section

variable {A B : ModelObj} {x : A.X} {U V : WeightedVariation A.M 0}

theorem empty (A : ModelObj) (x : A.X) : SplitFiber (A := A) (WeightedVariation.empty A.M 0) x :=
  ⟨0, Fin.elim0, Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0, @Subsingleton.elim (Mat 0) _ _ _⟩,
    fun i => i.elim0⟩

private theorem total_comp {k r s : ℕ} {P : Fin k → MTQuotient r 3}
    (hp : ∑ i, (P i).sectionMap * (P i).q = 1) (R : MTQuotient s r) :
    ∑ i, ((P i).comp R).sectionMap * ((P i).comp R).q = R.sectionMap * R.q := by
  have he (i) : ((P i).comp R).sectionMap * ((P i).comp R).q =
      R.sectionMap * ((P i).sectionMap * (P i).q) * R.q := by simp only [MTQuotient.comp, Matrix.mul_assoc]
  simp_rw [he]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, hp, Matrix.mul_one]

theorem plus (h : SplitFiber (A := A) U x) (g : SplitFiber (A := A) V x) :
    SplitFiber (A := A) (U.plus V) x := by
  obtain ⟨k, F, P, hs, hi⟩ := h
  obtain ⟨l, G, Q, ht, hj⟩ := g
  let R := Fin.append (fun i => (P i).comp (projLeft U.r V.r)) (fun j => (Q j).comp (projRight U.r V.r))
  have hb (z) : torusOperator 0 (U.plus V).V.label ((U.plus V).V.H x x) z =
      block (torusOperator 0 U.V.label (U.V.H x x) z) (torusOperator 0 V.V.label (V.V.H x x) z) :=
    torus_block _ _ _ (U.V.polarized x x (U.V.covers x)).basis (V.V.polarized x x (V.V.covers x)).basis z
  refine ⟨k+l, Fin.append F G, R, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i z hz
    rw [hb]
    induction i using Fin.addCases with
    | left i =>
      simp only [R, Fin.append_left, MTQuotient.comp]
      erw [Matrix.mul_assoc, project_left, ← Matrix.mul_assoc, hs.proj i z hz, Matrix.mul_assoc]
      rfl
    | right i =>
      simp only [R, Fin.append_right, MTQuotient.comp]
      erw [Matrix.mul_assoc, project_right, ← Matrix.mul_assoc, ht.proj i z hz, Matrix.mul_assoc]
      rfl
  · intro i z hz
    rw [hb]
    induction i using Fin.addCases with
    | left i =>
      simp only [R, Fin.append_left, MTQuotient.comp]
      erw [Matrix.mul_assoc, hs.lift i z hz, ← Matrix.mul_assoc, (lifts _ _).1, Matrix.mul_assoc]
      rfl
    | right i =>
      simp only [R, Fin.append_right, MTQuotient.comp]
      erw [Matrix.mul_assoc, ht.lift i z hz, ← Matrix.mul_assoc, (lifts _ _).2, Matrix.mul_assoc]
      rfl
  · change ∑ i, (R i).sectionMap * (R i).q = 1
    rw [Fin.sum_univ_add]
    simp only [R, Fin.append_left, Fin.append_right, total_comp hs.total, total_comp ht.total, sections_sum]
  · intro i
    induction i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right, hi, hj]

theorem sum (l : List (WeightedVariation A.M 0)) (h : ∀ T ∈ l, SplitFiber (A := A) T x) :
    SplitFiber (A := A) (WeightedVariation.sum l) x := by
  induction l with
  | nil => exact empty A x
  | cons T l ih => exact (h T (.head l)).plus (ih (fun S hS => h S (.tail T hS)))

theorem pullback {f : B.X → A.X} (hf : B.M.RegularInCharts A.M f) {y : B.X}
    (h : SplitFiber (A := A) U (f y)) :
    SplitFiber (A := B) (WeightedVariation.pullback hf U) y := h

theorem joint (B : ModelObj) (k : ℕ) (h : ∀ x, SplitFiber (A := A) U x) (y : (B.power A k).X) :
    SplitFiber (A := B.power A k) (B.joint A U k) y := by
  apply sum
  intro T hT
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hT
  exact (h (B.slot A k i y)).pullback (B.slot_regular A k i)

end
end ZilberPink.Fuchsian.SpinSquare.Dimension.SplitFiber

namespace ZilberPink.Coordinates.TernaryHeight

open Fuchsian.SpinSquare
noncomputable section

theorem Admissible.splitFiber {A : ModelObj} {U : WeightedVariation A.M 0} (h : Admissible U) (x : A.X) :
    Dimension.SplitFiber (A := A) U x := by
  obtain ⟨V, hw, rfl, hp, z, hi⟩ := h
  letI := A.M.pathConnected_points
  let γ := PathConnectedSpace.somePath (A.M.point x) (A.M.point z)
  let e := V.transportChange γ
  have hf : Polarized 0 V.label (V.Q z) (e.l * V.H x x) := hw ▸ V.polarized_transportedFrame γ
  let F : Dimension.Frame := ⟨_, _, _, hf, shape_of_adjacent hf (V.adjacent_of_positive_period hp)⟩
  have he := e.torusMatch_mul 0 V.label (V.polarized x x (V.covers x)).basis
  refine ⟨1, fun _ => F, fun _ => MTQuotient.ofChange e, ⟨fun _ => he, fun _ => he.inv, ?_⟩, fun _ => hi⟩
  rw [Fin.sum_univ_one]
  exact e.vl

end
end ZilberPink.Coordinates.TernaryHeight
