import ZilberPink.GlobalCounts.Degree
import ZilberPink.GlobalCounts.Galois
import ZilberPink.ModelConjugation.Models

/-!
# A coefficient tuple encoding the stabilizer of a closed member

Over any field of definition of the base, conjugates of a member
are distinguished by the conjugates of a single finite tuple.
When the orbit is countable, it is finite and its cardinality
is the joint field degree of the tuple.
-/

namespace ZilberPink.Coordinates.ModelConjugation
open Set MvPolynomial ConjugateCount
open private preserving from ZilberPink.FilteredLie.Actions
open private separator from ZilberPink.TernaryDescent.Fields
noncomputable section
variable {B : ModelObj} {σ τ : ℂ ≃+* ℂ}

def Action.trans (A : Action B σ) (D : Action B τ) : Action B (σ.trans τ) :=
  .ofField (e := A.e.trans D.e) (fun x => by
    change τ ∘ (σ ∘ B.M.normalizedCoords x) = B.M.normalizedCoords (D.e (A.e x))
    rw [A.field x,D.field])

theorem Action.trans_var (A : Action B σ) (D : Action B τ) (Y : Subvariety B.X) :
    (A.trans D).var Y = D.var (A.var Y) :=
  SetLike.coe_injective (image_image D.e A.e (Y : Set B.X)).symm

def orbit (B : ModelObj) (S : Finset ℂ) (Y : Subvariety B.X) : Set (Subvariety B.X) :=
  {Z | ∃ (σ : ℂ ≃+* ℂ) (_ : Fix σ S) (A : Action B σ), A.var Y = Z}

theorem orbit_self (S : Finset ℂ) (Y : Subvariety B.X) : Y ∈ orbit B S Y :=
  ⟨.refl ℂ,fun _ _ => rfl,.ofField (e := .refl _) (fun _ => rfl),SetLike.coe_injective (image_id _)⟩

theorem orbit_eq {S : Finset ℂ} {Y Z : Subvariety B.X} (h : Z ∈ orbit B S Y) :
    orbit B S Z = orbit B S Y := by
  have aux {Y Z : Subvariety B.X} (h : Z ∈ orbit B S Y) : orbit B S Z ⊆ orbit B S Y := by
    obtain ⟨σ,hσ,A,rfl⟩ := h
    rintro _ ⟨τ,hτ,D,rfl⟩
    exact ⟨σ.trans τ,fun c hc => (congrArg τ (hσ c hc)).trans (hτ c hc),A.trans D,A.trans_var D Y⟩
  refine subset_antisymm (aux h) (aux ?_)
  obtain ⟨σ,hσ,A,rfl⟩ := h
  exact ⟨σ.symm,hσ.symm,A.symm,A.var.symm_apply_apply Y⟩

private theorem coordinates (A : Action B σ) (Y : Subvariety B.X) (he : A.var Y = Y) :
    σ ∈ preserving (B.M.normalizedCoords '' (Y : Set B.X)) := by
  intro v
  have hv (x) : A.e x ∈ (Y : Set B.X) ↔ x ∈ (Y : Set B.X) := by
    have := A.mem Y x
    rwa [he] at this
  constructor
  · rintro ⟨y,hy,he⟩
    obtain ⟨x,rfl⟩ := A.e.surjective y
    exact ⟨x,(hv x).mp hy,funext fun i => σ.injective (congrFun ((A.field x).trans he) i)⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨A.e x,(hv x).mpr hx,(A.field x).symm⟩

private theorem defining_equations (Y : Subvariety B.X) :
    ∃ F : Finset (PrimeChart.Pol B.n),
      (∀ p ∈ F, (∃ d, p.IsHomogeneous d) ∧ RiemannCover.FixedPoly (preserving (B.M.normalizedCoords '' (Y : Set B.X))) p) ∧
      ∀ x, x ∈ (Y : Set B.X) ↔ ∀ p ∈ F, eval (B.M.rep x) p = 0 := by
  let E := {p : PrimeChart.Pol B.n | (∃ d, p.IsHomogeneous d) ∧
    RiemannCover.FixedPoly (preserving (B.M.normalizedCoords '' (Y : Set B.X))) p ∧
    ∀ y ∈ (Y : Set B.X), eval (B.M.rep y) p = 0}
  have hf : (Ideal.span E).FG := IsNoetherian.noetherian _
  obtain ⟨F,hFE,hF⟩ := (Submodule.fg_span_iff_fg_span_finset_subset E).mp hf
  refine ⟨F,fun _ hp => ⟨(hFE hp).1,(hFE hp).2.1⟩,fun x => ⟨fun hx p hp => (hFE hp).2.2 x hx,fun hx => ?_⟩⟩
  have hv : E ⊆ RingHom.ker (eval (B.M.rep x)) := by
    rw [←Submodule.span_le,hF,Submodule.span_le]
    exact hx
  by_contra hn
  obtain ⟨q,d,hd,hp,hz,he⟩ := separator Y.isClosed hn
  exact he (hv ⟨⟨d,hd⟩,hp,hz⟩)

/-- The tuple lists coefficients sufficient to define the subvariety,
and every coordinate of the tuple is fixed by its stabilizer. -/
theorem exists_orbit_tuple (Y : Subvariety B.X) :
    ∃ (n : ℕ) (v : Vec n) (F : Finset (PrimeChart.Pol B.n)),
      (∀ p ∈ F, (∃ d, p.IsHomogeneous d) ∧ ∀ m ∈ p.support, p.coeff m ∈ range v) ∧
      (∀ x, x ∈ (Y : Set B.X) ↔ ∀ p ∈ F, eval (B.M.rep x) p = 0) ∧
      ∀ (σ τ : ℂ ≃+* ℂ) (A : Action B σ) (D : Action B τ), A.var Y = D.var Y ↔ σ ∘ v = τ ∘ v := by
  classical
  obtain ⟨F,hF,he⟩ := defining_equations (B := B) Y
  let S := F.biUnion (fun p => p.support.image p.coeff)
  let e := (Fintype.equivFin S).symm
  let v := Subtype.val ∘ e
  have hv (a) : a ∈ range v ↔ a ∈ S :=
    ⟨fun ⟨i,hi⟩ => hi ▸ (e i).property,fun ha => ⟨e.symm ⟨a,ha⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩⟩
  have hc (p) (hp : p ∈ F) (m) (hm : m ∈ p.support) : p.coeff m ∈ S :=
    Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_image_of_mem _ hm⟩
  have hfix (σ : ℂ ≃+* ℂ) (A : Action B σ) : A.var Y = Y ↔ Fix σ S := by
    constructor
    · intro h a ha
      obtain ⟨p,hp,hp'⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hp'
      have hh := congrArg (coeff m) ((hF p hp).2 σ (coordinates A Y h))
      rwa [coeff_map] at hh
    intro hs
    apply SetLike.coe_injective
    ext y
    obtain ⟨x,rfl⟩ := A.e.surjective y
    rw [A.mem,he,he]
    refine forall₂_congr fun p hp => ?_
    obtain ⟨d,hd⟩ := (hF p hp).1
    obtain ⟨c,hn,hx⟩ := A.spec x
    have ht : MvPolynomial.map σ.toRingHom p = p := by
      ext m
      rw [coeff_map]
      by_cases hm : m ∈ p.support
      · exact hs _ (hc p hp m hm)
      rw [notMem_support_iff.mp hm,map_zero]
    have hh := MvPolynomial.map_eval σ.toRingHom (B.M.rep x) p
    rw [ht] at hh
    rw [hx,Chow.eval_smul_of_homogeneous hd,mul_eq_zero,or_iff_right (pow_ne_zero _ hn)]
    exact (map_eq_zero σ.toRingHom).symm.trans (by rw [hh];rfl)
  refine ⟨_,v,F,fun p hp => ⟨(hF p hp).1,fun m hm => (hv _).mpr (hc p hp m hm)⟩,he,?_⟩
  intro σ τ A D
  have h := hfix (σ.trans τ.symm) (A.trans D.symm)
  rw [A.trans_var] at h
  change D.var.symm (A.var Y) = Y ↔ _ at h
  constructor
  · intro h'
    have hs := h.mp (by rw [h',D.var.symm_apply_apply])
    exact funext fun i => τ.symm.injective ((hs _ (e i).property).trans (τ.symm_apply_apply _).symm)
  intro h'
  apply D.var.symm.injective
  rw [D.var.symm_apply_apply,h]
  intro a ha
  obtain ⟨i,rfl⟩ := (hv a).mpr ha
  exact (congrArg τ.symm (congrFun h' i)).trans (τ.symm_apply_apply _)

/-- No field for the individual member needs to be fixed in advance. -/
theorem orbit_of_countable (S : Finset ℂ) (hS : ∀ σ, Fix σ S → Nonempty (Action B σ))
    (Y : Subvariety B.X) (hc : (orbit B S Y).Countable) :
    (orbit B S Y).Finite ∧ ∃ (n : ℕ) (v : Vec n) (F : Finset (PrimeChart.Pol B.n)),
      (∀ p ∈ F, (∃ d, p.IsHomogeneous d) ∧ ∀ m ∈ p.support, p.coeff m ∈ range v) ∧
      (∀ x, x ∈ (Y : Set B.X) ↔ ∀ p ∈ F, eval (B.M.rep x) p = 0) ∧
      (orbit B S Y).ncard = relDegree S v ∧ 0 < relDegree S v := by
  classical
  obtain ⟨n,v,F,hF,he,h⟩ := exists_orbit_tuple (B := B) Y
  let O := orbit B S Y
  let R := tupleOrbit (S : Set ℂ) v
  choose σ hs A hA using fun z : O => z.property
  let f : O → R := fun z => ⟨σ z ∘ v,σ z,hs z,rfl⟩
  have hi : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    have ht := (h _ _ (A x) (A y)).mpr (congrArg Subtype.val hxy)
    rwa [hA,hA] at ht
  have hu : Function.Surjective f := by
    rintro ⟨_,τ,hτ,rfl⟩
    obtain ⟨D⟩ := hS τ hτ
    let z : O := ⟨D.var Y,τ,hτ,D,rfl⟩
    exact ⟨z,Subtype.ext ((h _ _ (A z) D).mp (hA z))⟩
  letI : Countable O := hc.to_subtype
  have hct : R.Countable := Set.countable_coe_iff.mp hu.countable
  obtain ⟨hr,hd⟩ := relDegree_orbit_of_countable hct
  letI := hr.fintype
  haveI : Finite O := Finite.of_injective _ hi
  exact ⟨Set.toFinite O,n,v,F,hF,he,(Nat.card_congr (Equiv.ofBijective f ⟨hi,hu⟩)).trans hd,
    relDegree_pos_of_countable hct⟩

end
end ZilberPink.Coordinates.ModelConjugation

/-! ## Geometric degree in a conjugate projective embedding -/

namespace ZilberPink.Coordinates.ModelConjugation
open Set LinearDegree
noncomputable section
variable {B : ModelObj} {σ : ℂ ≃+* ℂ} (A : Action B σ)

private theorem planes_mem {m : ℕ} (v : Rows m B.n) (x : B.X) :
    A.e x ∈ planes B (σ ∘ v) ↔ x ∈ planes B v := by
  obtain ⟨c,hc,he⟩ := A.spec x
  have h (i) : (∑ j, (σ ∘ v) (i,j) * B.M.rep (A.e x) j) = c * σ (∑ j, v (i,j) * B.M.rep x j) := by
    simp only [he,Pi.smul_apply,smul_eq_mul,Function.comp_apply,map_sum,map_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [planes,mem_setOf_eq,h,mul_eq_zero,hc,false_or,map_eq_zero]

theorem Action.degree (Y : Subvariety B.X) : degree B (A.var Y) = degree B Y := by
  obtain ⟨f,hf,h⟩ := (degree_spec B Y).1
  apply HasDegree.eq
  unfold HasDegree
  rw [A.sdim Y]
  let g := MvPolynomial.map σ.toRingHom f
  have hg : g ≠ 0 := by
    intro he
    apply hf
    ext m
    have ht := congrArg (MvPolynomial.coeff m) he
    simpa [g,MvPolynomial.coeff_map] using ht
  refine ⟨g,hg,fun u hu => ?_⟩
  let v := σ.symm ∘ u
  have hv : σ ∘ v = u := funext fun _ => σ.apply_symm_apply _
  have he : MvPolynomial.eval v f ≠ 0 := by
    have he := MvPolynomial.map_eval σ.toRingHom v f
    rw [show σ.toRingHom ∘ v = u from hv] at he
    exact fun h' => hu (he.symm.trans (by rw [h',map_zero]))
  obtain ⟨ha,hb⟩ := h v he
  have heq : (A.var Y : Set B.X) ∩ planes B u = A.e '' ((Y : Set B.X) ∩ planes B v) := by
    ext y
    obtain ⟨x,rfl⟩ := A.e.surjective y
    rw [A.e.injective.mem_set_image,mem_inter_iff,A.mem,←hv,planes_mem]
    rfl
  rw [heq]
  exact ⟨ha.image _,(ncard_image_of_injective _ A.e.injective).trans hb⟩

end
end ZilberPink.Coordinates.ModelConjugation
