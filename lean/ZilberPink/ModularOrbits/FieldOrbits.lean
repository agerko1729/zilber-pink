import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import ZilberPink.FilteredLie.Actions

/-!
# Retaining conjugates over a transcendental field

Fixing finitely many additional complex numbers costs a bounded
factor in the size of an algebraic orbit over a subfield of ℂ.
This factor is independent of the point and its degree.
-/

namespace ZilberPink.ConjugateCount
open Set
open private extend_on_basis from ZilberPink.ComplexRational
noncomputable section

def scalarOrbit (S : Set ℂ) (z : ℂ) : Set ℂ :=
  {w | ∃ σ : ℂ ≃+* ℂ, (∀ c ∈ S, σ c = c) ∧ σ z = w}

theorem scalarOrbit_anti {S T : Set ℂ} (hst : S ⊆ T) (z : ℂ) :
    scalarOrbit T z ⊆ scalarOrbit S z :=
  fun _ ⟨σ,hσ,he⟩ => ⟨σ,fun _ hc => hσ _ (hst hc),he⟩

variable (K : IntermediateField ℚ ℂ)

theorem scalarOrbit_finite {z : ℂ} (h : IsAlgebraic K z) : (scalarOrbit K z).Finite := by
  obtain ⟨p,hp,hz⟩ := h
  apply (Polynomial.finite_setOf_isRoot (Polynomial.map_ne_zero (f := algebraMap K ℂ) hp)).subset
  rintro _ ⟨σ,hσ,rfl⟩
  let f : ℂ →ₐ[K] ℂ := { σ.toRingHom with commutes' := fun c => hσ c.val c.property }
  change (p.map (algebraMap K ℂ)).eval (σ z) = 0
  rw [Polynomial.eval_map]
  exact (Polynomial.aeval_algHom_apply f z p).trans (by rw [hz,map_zero])

private theorem basis_lift {b : Set ℂ} (hb : IsTranscendenceBasis (algebraicClosure K ℂ) (Subtype.val : b → ℂ))
    {σ : ℂ ≃+* ℂ} (hσ : ∀ c ∈ K, σ c = c) :
    ∃ τ : ℂ ≃+* ℂ, (∀ c ∈ IntermediateField.adjoin K b, τ c = c) ∧
      ∀ z : ℂ, IsAlgebraic K z → τ z = σ z := by
  let E := algebraicClosure K ℂ
  let f : ℂ ≃ₐ[K] ℂ := AlgEquiv.ofRingEquiv (f := σ) (fun c : K => hσ c.val c.property)
  have h (g : ℂ ≃ₐ[K] ℂ) (x : E) : g x.val ∈ E :=
    mem_algebraicClosure_iff.mpr (IsAlgebraic.algHom g.toAlgHom (mem_algebraicClosure_iff.mp x.property))
  let e : E ≃+* E :=
    { toFun := fun x => ⟨f x.val,h f x⟩
      invFun := fun x => ⟨f.symm x.val,h f.symm x⟩
      left_inv := fun x => Subtype.ext (f.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (f.apply_symm_apply x.val)
      map_add' := fun x y => Subtype.ext (map_add f x.val y.val)
      map_mul' := fun x y => Subtype.ext (map_mul f x.val y.val) }
  obtain ⟨τ,hτ⟩ := extend_on_basis hb (MvPolynomial.mapEquiv b e)
  have hfix (x : E) : τ x.val = σ x.val := by
    change τ (algebraMap E ℂ x) = algebraMap E ℂ (e x)
    simpa using hτ (MvPolynomial.C x)
  refine ⟨τ,?_,fun z hz => hfix ⟨z,mem_algebraicClosure_iff.mpr hz⟩⟩
  intro x hx
  refine IntermediateField.adjoin_induction K (p := fun t _ => τ t = t) ?_ ?_ ?_ ?_ ?_ hx
  · intro t ht
    simpa using hτ (MvPolynomial.X (⟨t,ht⟩ : b))
  · exact fun c => (hfix (algebraMap K E c)).trans (hσ _ c.property)
  · intro a b _ _ ha hb'
    rw [map_add,ha,hb']
  · intro a _ ha
    rw [map_inv₀,ha]
  intro a b _ _ ha hb'
  rw [map_mul,ha,hb']

theorem scalarOrbit_retained (S : Finset ℂ) :
    ∃ C : ℕ, ∀ z : ℂ, IsAlgebraic K z →
      (scalarOrbit K z).ncard ≤ C * (scalarOrbit ((K : Set ℂ) ∪ S) z).ncard := by
  classical
  let E := algebraicClosure K ℂ
  obtain ⟨b,hb⟩ := exists_isTranscendenceBasis E ℂ
  letI : FaithfulSMul K E := (faithfulSMul_iff_algebraMap_injective K E).mpr (algebraMap K E).injective
  have hK := (Algebra.IsAlgebraic.isTranscendenceBasis_iff K E).mpr hb
  let L := (IntermediateField.adjoin K b).restrictScalars ℚ
  have hl : Algebra.IsAlgebraic L ℂ := by
    have h := hK.isAlgebraic_field
    rw [Subtype.range_coe] at h
    exact h
  let T := {σ : ℂ ≃+* ℂ | ∀ c ∈ L, σ c = c}
  let f := fun (σ : T) (x : S) => σ.val x.val
  have hf : (range f).Finite := by
    apply (Set.Finite.pi' (fun x : S => scalarOrbit_finite L (hl.isAlgebraic x.val))).subset
    rintro _ ⟨σ,rfl⟩ x
    exact ⟨σ.val,σ.property,rfl⟩
  choose g hg using fun x : range f => x.property
  refine ⟨(range f).ncard,fun z hz => ?_⟩
  let A := scalarOrbit K z
  let B := scalarOrbit ((K : Set ℂ) ∪ S) z
  have hB : B.Finite := (scalarOrbit_finite K hz).subset (scalarOrbit_anti subset_union_left z)
  have hfix (σ : T) (c : ℂ) (hc : c ∈ K) : σ.val c = c :=
    σ.property _ ((IntermediateField.adjoin K b).algebraMap_mem ⟨c,hc⟩)
  let w := fun t : (range f) × B => (g t.1).val t.2.val
  have hcov : A ⊆ range w := by
    rintro _ ⟨σ,hσ,rfl⟩
    obtain ⟨τ,hτ,he⟩ := basis_lift K hb hσ
    let u : T := ⟨τ,hτ⟩
    let i : range f := ⟨f u,mem_range_self u⟩
    let ρ := (g i).val
    have hρ (x) (hx : x ∈ (K : Set ℂ) ∪ S) : ρ x = τ x := by
      rcases hx with hk | hs
      · exact (hfix (g i) x hk).trans (hfix u x hk).symm
      exact congrFun (hg i) ⟨x,hs⟩
    have hmem : ρ.symm (τ z) ∈ B := ⟨τ.trans ρ.symm,fun x hx => by
      change ρ.symm (τ x) = x
      rw [←hρ x hx,ρ.symm_apply_apply],rfl⟩
    exact ⟨(i,⟨_,hmem⟩),(ρ.apply_symm_apply (τ z)).trans (he z hz)⟩
  letI := hf.fintype
  letI := hB.fintype
  apply (ncard_le_ncard hcov (finite_range w)).trans
  rw [←image_univ]
  exact (ncard_image_le (finite_univ)).trans_eq (by rw [ncard_univ,Nat.card_prod]; rfl)

end
end ZilberPink.ConjugateCount

/-!
## Coordinate tails on a relative orbit

Over a fixed collection of constants, all fibers of the projection
of a finite tuple orbit to a coordinate orbit have equal size.
-/

namespace ZilberPink.ConjugateCount
open Set Coordinates
noncomputable section

variable {n : ℕ}

def tupleOrbit (S : Set ℂ) (v : Vec n) : Set (Vec n) :=
  {u | ∃ σ : ℂ ≃+* ℂ, (∀ c ∈ S, σ c = c) ∧ σ ∘ v = u}

theorem tupleOrbit_self (S : Set ℂ) (v : Vec n) : v ∈ tupleOrbit S v :=
  ⟨RingEquiv.refl ℂ,fun _ _ => rfl,rfl⟩

variable {S : Set ℂ} {v : Vec n}

theorem tupleOrbit_finite (h : ∀ i, (scalarOrbit S (v i)).Finite) : (tupleOrbit S v).Finite := by
  apply (Set.Finite.pi' h).subset
  rintro _ ⟨σ,hσ,rfl⟩ i
  exact ⟨σ,hσ,rfl⟩

theorem tupleOrbit_coord (S : Set ℂ) (v : Vec n) (i : Fin n) :
    (fun w : Vec n => w i) '' tupleOrbit S v = scalarOrbit S (v i) := by
  ext t
  constructor
  · rintro ⟨_,⟨σ,hs,rfl⟩,rfl⟩
    exact ⟨σ,hs,rfl⟩
  rintro ⟨σ,hs,rfl⟩
  exact ⟨_,⟨σ,hs,rfl⟩,rfl⟩

theorem orbit_coord_le (h : (tupleOrbit S v).Finite) (i : Fin n) :
    (scalarOrbit S (v i)).ncard ≤ (tupleOrbit S v).ncard := by
  rw [←tupleOrbit_coord]
  exact ncard_image_le h

private theorem proportion {A : Finset (Vec n)} (hA : (A : Set (Vec n)) = tupleOrbit S v)
    (i : Fin n) (D : Set ℂ) [DecidablePred (· ∈ D)] {r : ℕ}
    (h : (scalarOrbit S (v i) ∩ D).ncard * r ≤ (scalarOrbit S (v i)).ncard) :
    (A.filter fun u => u i ∈ D).card * r ≤ A.card := by
  classical
  let f := fun u : Vec n => u i
  let B := A.image f
  have hB : (B : Set ℂ) = scalarOrbit S (v i) := by rw [Finset.coe_image,hA,tupleOrbit_coord]
  have ha (u) : u ∈ A ↔ u ∈ tupleOrbit S v := by rw [←hA]; rfl
  have hb (z) : z ∈ B ↔ z ∈ scalarOrbit S (v i) := by rw [←hB]; rfl
  let F := fun z : ℂ => A.filter fun u => f u = z
  have hinj (σ : ℂ ≃+* ℂ) : Function.Injective (fun u : Vec n => σ ∘ u) :=
    fun _ _ he => funext fun j => σ.injective (congrFun he j)
  have hle (z : ℂ) (σ : ℂ ≃+* ℂ) (hσ : ∀ c ∈ S, σ c = c) : (F z).card ≤ (F (σ z)).card := by
    rw [←Finset.card_image_of_injective (F z) (hinj σ)]
    apply Finset.card_le_card
    intro u hu
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hw,he⟩ := Finset.mem_filter.mp hw
    obtain ⟨τ,hτ,rfl⟩ := (ha _).mp hw
    have ht (c) (hc : c ∈ S) : (τ.trans σ) c = c := (congrArg σ (hτ c hc)).trans (hσ c hc)
    exact Finset.mem_filter.mpr ⟨(ha _).mpr ⟨τ.trans σ,ht,rfl⟩,congrArg σ he⟩
  let d := (F (v i)).card
  have hh (z : ℂ) (hz : z ∈ B) : (F z).card = d := by
    obtain ⟨σ,hσ,rfl⟩ := (hb _).mp hz
    apply le_antisymm _ (hle _ σ hσ)
    have ht := hle (σ (v i)) σ.symm (fun c hc => σ.injective ((σ.apply_symm_apply c).trans (hσ c hc).symm))
    rwa [σ.symm_apply_apply] at ht
  have hAB : A.card = B.card * d := calc
    _ = ∑ z ∈ B, (F z).card := Finset.card_eq_sum_card_fiberwise (fun _ hu => Finset.mem_image_of_mem f hu)
    _ = _ := by rw [Finset.sum_congr rfl hh]; simp
  let C := B.filter fun z => z ∈ D
  have he : (C : Set ℂ) = scalarOrbit S (v i) ∩ D := by
    ext t
    change t ∈ C ↔ _
    exact Finset.mem_filter.trans (and_congr_left fun _ => hb _)
  have hsub : A.filter (fun u => u i ∈ D) ⊆ C.biUnion F := by
    intro u hu
    obtain ⟨ha',hu⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_biUnion.mpr ⟨u i,Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f ha',hu⟩,
      Finset.mem_filter.mpr ⟨ha',rfl⟩⟩
  have hC : (A.filter fun u => u i ∈ D).card ≤ C.card * d := calc
    _ ≤ ∑ z ∈ C, (F z).card := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ = _ := by rw [Finset.sum_congr rfl (fun z hz => hh z (Finset.mem_filter.mp hz).1)]; simp [C]
  rw [←he,←hB,ncard_coe_finset,ncard_coe_finset] at h
  calc
    _ ≤ C.card * d * r := Nat.mul_le_mul_right r hC
    _ = C.card * r * d := mul_right_comm ..
    _ ≤ _ := hAB.symm ▸ Nat.mul_le_mul_right d h

/-- The size of the joint orbit can be arbitrarily larger than each
individual orbit. The coordinatewise tail bound still suffices. -/
theorem tupleOrbit_packet (ht : (tupleOrbit S v).Finite) {D : Set ℂ}
    (h : ∀ i, (scalarOrbit S (v i) ∩ D).ncard * (2*(n+1)) ≤ (scalarOrbit S (v i)).ncard) :
    ∃ E : Finset (Vec n), (tupleOrbit S v).ncard ≤ 2 * E.card ∧
      ∀ u ∈ E, u ∈ tupleOrbit S v ∧ ∀ i, u i ∉ D := by
  classical
  let A := ht.toFinset
  let F (i : Fin n) := A.filter fun u => u i ∈ D
  let B := Finset.univ.biUnion F
  have hB : B ⊆ A := by
    rintro u hu
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hu
    exact (Finset.mem_filter.mp hi).1
  have hb : B.card * (2*(n+1)) ≤ n * A.card := calc
    _ ≤ (∑ i, (F i).card) * (2*(n+1)) := Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin n, A.card := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => proportion ht.coe_toFinset i D (h i)
    _ = _ := by simp
  refine ⟨A \ B,?_,fun u hu => ?_⟩
  · have hd := Finset.card_sdiff_add_card_eq_card hB
    rw [ncard_eq_toFinset_card _ ht]
    change A.card ≤ _
    nlinarith only [hb,hd]
  obtain ⟨hu,hv⟩ := Finset.mem_sdiff.mp hu
  exact ⟨ht.mem_toFinset.mp hu,fun i hi => hv
    (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hu,hi⟩⟩)⟩

end
end ZilberPink.ConjugateCount
