import ZilberPink.AndreOort.Theorem
import ZilberPink.ClosedAtypicalComponents
import ZilberPink.ComparisonMovingPattern
import ZilberPink.HeckeExcessBound

/-!
# Special subvarieties as components of Hecke and CM equations

Leave one coordinate free in each moving class. Each remaining
coordinate is either fixed at a CM parameter or related to one
free coordinate by a positive-determinant Hecke correspondence.
The correspondence uses all integral matrices of the indicated
determinant. Every irreducible component has the expected
dimension, by the dimension bound for fibers of a regular map.
-/

namespace ZilberPink.Legendre.HeckeExcess

open Set Coordinates DisjointCusp TriangleCusp ModelObj Factors AffineLine HorizontalDimension
noncomputable section
variable {k : ℕ}

/-- The constraint on one coordinate outside the free set. -/
inductive HeckeRule (F : Finset (Fin k))
  | fixed (a : exceptional)
  | related (j : F) (N : ℕ) (positive : 0 < N)

def HeckeRule.holds {F : Finset (Fin k)} (i : Fin k) (u : Vec k) : HeckeRule F → Prop
  | .fixed a => u i = a.val
  | .related j N _ => CM.Correspondence N (jInvariant (u j.val)) (jInvariant (u i))

structure HeckePattern (k : ℕ) where
  free : Finset (Fin k)
  rule : ↥(freeᶜ) → HeckeRule free

def HeckePattern.locus (P : HeckePattern k) : Set (power k).X :=
  {x | ∀ i : ↥(P.freeᶜ), (P.rule i).holds i.val (parameters x)}

variable (P : HeckePattern k) {Y : Subvariety (power k).X}

theorem HeckePattern.rank_le (hY : (Y : Set (power k).X) ⊆ P.locus) :
    (joint k).V.data.a Y ≤ P.free.card := by
  classical
  obtain ⟨x,hx,hr⟩ := ((joint k).V.domain_isGreatest Y).1
  let u := parameters x
  let f := fun i : Fin k => {j | PeriodMatch (u i) (u j)}
  have hi : parameterClasses u ⊆ f '' (P.free : Set (Fin k)) := by
    rintro _ ⟨i,hn,rfl⟩
    by_cases he : i ∈ P.free
    · exact ⟨i,he,rfl⟩
    let t : ↥(P.freeᶜ) := ⟨i,Finset.mem_compl.mpr he⟩
    have hh := hY hx t
    cases h : P.rule t with
    | fixed a =>
      rw [h] at hh
      exact (hn (show u i ∈ exceptional from (show u i = a.val from hh).symm ▸ a.property)).elim
    | related j N hN =>
      rw [h] at hh
      have hu : PeriodMatch (u j) (u i) := (IsogenyHeight.periodMatch_iff_correspondence
        (coord_notMem _) (coord_notMem _)).mpr ⟨N,hN,hh⟩
      exact ⟨j.val,j.property,(same_class_iff (periods u) j.val i).mpr hu⟩
  rw [← hr,(ordinary_decomposition k).rank]
  exact Int.ofNat_le.mpr ((ncard_le_ncard hi (P.free.finite_toSet.image f)).trans
    ((ncard_image_le P.free.finite_toSet).trans_eq (ncard_coe_finset _)))

theorem special_iff_hecke_pattern (Y : Subvariety (power k).X) :
    Y ∈ (joint k).V.data.special ↔ ∃ P : HeckePattern k,
      (Y : Set (power k).X) ⊆ P.locus ∧ sdim Y = P.free.card := by
  classical
  rw [special_iff,Variation.source_defect_sdim,sub_eq_zero]
  constructor
  · intro he
    obtain ⟨x,_,hp,hd⟩ := (ordinary_decomposition k).domain_pattern (origin.slot_regular line k) Y
    let u := parameters x
    obtain ⟨v,hv⟩ := Factors.exists_representatives u
    let F := Finset.univ.image v
    have h (i : ↥(Fᶜ)) : ∃ r : HeckeRule F, ∀ y ∈ (Y : Set (power k).X), r.holds i.val (parameters y) := by
      by_cases hc : u i.val ∈ exceptional
      · exact ⟨.fixed ⟨_,hc⟩,hp.fixed _ hc⟩
      obtain ⟨j,hj⟩ := hv i.val hc
      obtain ⟨G,hG,hh⟩ := hp.curve _ _ hj
      obtain ⟨N,hN,hg⟩ := PeriodSquare.Graph.exists_atDet hG
      refine ⟨.related ⟨v j,Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩ N hN,fun y hy => ?_⟩
      have hz := hg (hh y hy)
      change CM.Correspondence N (jInvariant (parameters y (v j))) (jInvariant (parameters y i.val))
      exact hz
    choose r hr using h
    let P : HeckePattern k := ⟨F,r⟩
    have hY : (Y : Set (power k).X) ⊆ P.locus := fun y hy i => hr i y hy
    have hf : F.card ≤ (parameterClasses u).ncard := Finset.card_image_le.trans_eq (by simp)
    exact ⟨P,hY,le_antisymm (he ▸ P.rank_le hY) ((Int.ofNat_le.mpr hf).trans_eq (hd.symm.trans he))⟩
  rintro ⟨P,hY,hd⟩
  exact ((P.rank_le hY).trans_eq hd.symm).antisymm (dimension_ordinary Y)

open private test from ZilberPink.ComparisonMovingPattern

private theorem HeckeRule.equation {F : Finset (Fin k)} (i : Fin k) (r : HeckeRule F) :
    ∃ f : (power k).X → ℂ, Scalar (power k) f ∧
      ∀ x, r.holds i (parameters x) ↔ f x = 0 := by
  cases r with
  | fixed a =>
    have ht : Scalar line coord := by
      intro x
      refine ⟨univ,0,0,![1,MvPolynomial.X 1],fun _ => 1,isOpen_univ,mem_univ _,?_⟩
      intro y _
      refine ⟨one_ne_zero,one_ne_zero,?_⟩
      intro j
      fin_cases j <;> simp [line]
    have hi : Scalar (power k) (fun x => parameters x i) := ht.comp (origin.slot_regular line k i)
    exact ⟨_,hi.add (Scalar.const _ (-a.val)),fun _ => sub_eq_zero.symm⟩
  | related j N hN =>
    obtain ⟨p,hp⟩ := test N hN
    let u := fun x : (power k).X => ![jInvariant (parameters x j.val),jInvariant (parameters x i)]
    have hu (l) : Scalar (power k) (fun x => u x l) := by
      fin_cases l
      · exact regular_jMap.comp (origin.slot_regular line k j.val)
      exact regular_jMap.comp (origin.slot_regular line k i)
    have hq (q : MvPolynomial (Fin 2) ℂ) : Scalar (power k) (fun x => MvPolynomial.eval (u x) q) := by
      induction q using MvPolynomial.induction_on with
      | C a => simpa only [MvPolynomial.eval_C] using Scalar.const (power k) a
      | add _ _ ha hb => simpa only [map_add] using ha.add hb
      | mul_X _ l ha => simpa only [map_mul,MvPolynomial.eval_X] using ha.mul (hu l)
    exact ⟨_,hq p,fun x => hp (u x)⟩

open ProjectiveModel

private theorem HeckePattern.fiber :
    ∃ f : (power k).X → (target P.freeᶜ.card).X, (power k).M.RegularInCharts (target P.freeᶜ.card).M f ∧
      P.locus = fiberIn f (whole (power k).X) (into 0) := by
  classical
  choose a ha he using fun i : ↥(P.freeᶜ) => (P.rule i).equation i.val
  let e := (P.freeᶜ).equivFin
  let u : (power k).X → Vec P.freeᶜ.card := fun x j => a (e.symm j) x
  refine ⟨into ∘ u,PeriodAffine.regular_tuple (fun j => ha (e.symm j)),?_⟩
  ext x
  constructor
  · intro hx
    exact ⟨mem_univ _,congrArg into (funext (fun j => (he _ _).mp (hx (e.symm j))))⟩
  rintro ⟨_,hx⟩ i
  have hu : u x = 0 := by
    have ht := congrArg (fun y => PeriodAffine.coords ((PeriodAffine.model _).point y))
      (show PeriodAffine.into (u x) = PeriodAffine.into 0 from hx)
    simpa only [PeriodAffine.coords_into] using ht
  exact (he i x).mpr (by simpa only [u,Equiv.symm_apply_apply,Pi.zero_apply] using congrFun hu (e i))

theorem HeckePattern.isClosed : IsClosed P.locus := by
  obtain ⟨f,hf,he⟩ := P.fiber
  rw [he]
  exact hf.closed_fiberIn _ _

/-- Every irreducible component has one dimension per free coordinate. -/
theorem HeckePattern.component_iff (Y : Subvariety (power k).X) :
    Y ∈ maximalMembers (inside P.locus) ↔ (Y : Set (power k).X) ⊆ P.locus ∧ sdim Y = P.free.card := by
  have hle (Z : Subvariety (power k).X) (hZ : Z ∈ inside P.locus) : sdim Z ≤ P.free.card :=
    (dimension_ordinary Z).trans (P.rank_le hZ)
  constructor
  · intro hY
    refine ⟨hY.1,le_antisymm (hle Y hY.1) ?_⟩
    obtain ⟨f,hf,he⟩ := P.fiber
    rw [he] at hY
    have hd := hf.fiber_dim hY
    let A := target P.freeᶜ.card
    have hl := (sdim_strictMono A.smooth.1).monotone (le_whole (hf.imageClosure (whole (power k).X)))
    rw [show sdim (whole A.X) = P.freeᶜ.card from AffinePrincipal.dimension _ _] at hl
    have hk : sdim (whole (power k).X) = k := by
      rw [origin.dim_power,origin_dimension,show sdim (whole line.X) = 1 from sdim_whole twice]
      ring
    rw [hk] at hd
    have hcard : P.freeᶜ.card = k - P.free.card := by rw [Finset.card_compl,Fintype.card_fin]
    have hb : P.free.card ≤ k := by simpa using P.free.card_le_univ
    omega
  rintro ⟨hy,hd⟩
  exact ⟨hy,fun Z hZ ht => ((sdim_strictMono (power k).smooth.1 ht).not_ge ((hle Z hZ).trans_eq hd.symm))⟩

theorem special_iff_hecke_component (Y : Subvariety (power k).X) :
    Y ∈ (joint k).V.data.special ↔ ∃ P : HeckePattern k, Y ∈ maximalMembers (inside P.locus) := by
  simp only [special_iff_hecke_pattern,HeckePattern.component_iff]

end
end ZilberPink.Legendre.HeckeExcess

/-!
## Dense tuples of singular moduli on the affine j-line

The modular invariants give a surjective regular map from a Legendre
power. Its inverse image of the singular tuples consists exactly of
the CM tuples. A finite special cover upstairs therefore gives a
finite cover by image closures downstairs.
-/

namespace ZilberPink.Legendre.HeckeExcess

open Set Coordinates DisjointCusp TriangleCusp ModelObj Factors AffineLine UpperCharts
noncomputable section

variable {k : ℕ}

/-- Tuples of classical modular invariants of imaginary quadratic arguments. -/
def singularTuples (k : ℕ) : Set (target k).X :=
  {y | ∀ i, ∃ z : ℂ, 0 < z.im ∧ QuadraticSlope z ∧ (AffinePrincipal.back 1 y).val i = Delta.J z + 768}

theorem invariants_mem_singularTuples (x : (power k).X) :
    invariants k x ∈ singularTuples k ↔ ∀ i, parameters x i ∈ exceptional := by
  simp only [singularTuples,mem_setOf_eq,invariants,Function.comp_apply,into,AffinePrincipal.back_into]
  refine forall_congr' fun i => ?_
  have hp : parameters x i ≠ 0 ∧ parameters x i ≠ 1 := by
    simpa [twice] using coord_notMem (origin.slot line k i x)
  exact (exceptional_iff_singular_modulus hp.1 hp.2).symm

theorem invariants_surjective (k : ℕ) : Function.Surjective (invariants k) := by
  intro y
  obtain ⟨x,hx⟩ := surjective_invariants k (AffinePrincipal.back 1 y).val
  exact ⟨x,(congrArg into hx).trans (AffinePrincipal.into_back 1 y)⟩

theorem andre_oort_invariants (C : Subvariety (target k).X) :
    closure ((C : Set (target k).X) ∩ singularTuples k) = (C : Set _) ↔
      ∃ Y ∈ (joint k).V.data.special, (regular_invariants k).imageClosure Y = C := by
  let f := regular_invariants k
  constructor
  · intro hd
    let A := invariants k ⁻¹' (C : Set (target k).X)
    let S := {Y ∈ inside A | Y ∈ (joint k).V.data.special}
    obtain ⟨F,hF,hf,he⟩ : FiniteUnion S := finite_maximal_special (C.isClosed.preimage f.continuous)
    have ht := hf.image f.imageClosure
    have hu : (C : Set (target k).X) ⊆ locus (f.imageClosure '' F) := by
      rw [←hd]
      refine closure_minimal ?_ (ht.isClosed_biUnion fun Z _ => Z.isClosed)
      rintro y ⟨hy,hs⟩
      obtain ⟨x,rfl⟩ := invariants_surjective k y
      have hc := ((ordinary_decomposition k).point_zero_iff x).mpr ((invariants_mem_singularTuples x).mp hs)
      have hp : point x ∈ S := ⟨singleton_subset_iff.mpr hy,
        (special_iff _).mpr (((joint k).V.source_defect_point x).trans hc)⟩
      have hx : x ∈ locus S := mem_iUnion₂.mpr ⟨point x,hp,rfl⟩
      obtain ⟨Y,hY,hx⟩ := mem_iUnion₂.mp (he ▸ hx)
      exact mem_iUnion₂.mpr ⟨f.imageClosure Y,⟨Y,hY,rfl⟩,subset_closure ⟨x,hx,rfl⟩⟩
    obtain ⟨_,⟨Y,hY,rfl⟩,hl⟩ := covered_by_one (target k) ht.countable hu
    exact ⟨Y,(hF hY).2,le_antisymm (closure_minimal (image_subset_iff.mpr (hF hY).1) C.isClosed) hl⟩
  rintro ⟨Y,hY,rfl⟩
  let C := f.imageClosure Y
  refine Subset.antisymm (closure_minimal inter_subset_left C.isClosed) ?_
  apply closure_minimal _ isClosed_closure
  apply image_subset_iff.mpr
  rw [←(andre_oort Y).mpr hY]
  refine closure_minimal ?_ (isClosed_closure.preimage f.continuous)
  rintro x ⟨hx,hc⟩
  exact subset_closure ⟨subset_closure ⟨x,hx,rfl⟩,(invariants_mem_singularTuples x).mpr hc⟩

end
end ZilberPink.Legendre.HeckeExcess
