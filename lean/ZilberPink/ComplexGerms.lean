import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Constructions

/-!
# Local holomorphic equations and constructibility

All statements are about germs in the classical topology.
Constructible germs also allow negation of equations.
-/

namespace ZilberPink.ComplexGerms

open Filter Set
open scoped Topology

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E']

/-- A germ given by simultaneous holomorphic equations. -/
def ZerosAt (S : Set E) (x : E) : Prop :=
  ∃ F : Finset (E → ℂ), (∀ f ∈ F, AnalyticAt ℂ f x) ∧
    ∀ᶠ y in 𝓝 x, y ∈ S ↔ ∀ f ∈ F, f y = 0

/-- A finite Boolean combination of holomorphic equation germs. -/
inductive ConstructibleAt : Set E → E → Prop
  | zero {f : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x) : ConstructibleAt {y | f y = 0} x
  | union {S T : Set E} {x : E} (hs : ConstructibleAt S x) (ht : ConstructibleAt T x) :
      ConstructibleAt (S ∪ T) x
  | compl {S : Set E} {x : E} (hs : ConstructibleAt S x) : ConstructibleAt Sᶜ x
  | congr {S T : Set E} {x : E} (hs : ConstructibleAt S x)
      (he : ∀ᶠ y in 𝓝 x, y ∈ S ↔ y ∈ T) : ConstructibleAt T x

variable {x : E} {S T : Set E}

namespace ConstructibleAt

theorem univ : ConstructibleAt (Set.univ : Set E) x :=
  (zero (f := fun _ => 0) analyticAt_const).congr (by simp)

theorem empty : ConstructibleAt (∅ : Set E) x := by
  simpa using (univ (x := x)).compl

theorem inter (hs : ConstructibleAt S x) (ht : ConstructibleAt T x) : ConstructibleAt (S ∩ T) x := by
  simpa only [compl_union, compl_compl] using (hs.compl.union ht.compl).compl

theorem biUnion {I : Type*} (F : Finset I) (A : I → Set E)
    (h : ∀ i ∈ F, ConstructibleAt (A i) x) : ConstructibleAt (⋃ i ∈ F, A i) x := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using (empty (x := x))
  | insert i F hi ih =>
      rw [Finset.set_biUnion_insert]
      exact (h i (by simp)).union (ih (fun j hj => h j (by simp [hj])))

theorem iUnion {I : Type*} [Finite I] {A : I → Set E} (h : ∀ i, ConstructibleAt (A i) x) :
    ConstructibleAt (⋃ i, A i) x := by
  letI := Fintype.ofFinite I
  simpa using biUnion Finset.univ A (fun i _ => h i)

theorem iInter {I : Type*} [Finite I] {A : I → Set E} (h : ∀ i, ConstructibleAt (A i) x) :
    ConstructibleAt (⋂ i, A i) x := by
  simpa only [compl_iUnion, compl_compl] using (iUnion (fun i => (h i).compl)).compl

theorem preimage {x' : E'} {g : E' → E} (h : ConstructibleAt S x)
    (ha : AnalyticAt ℂ g x') (he : g x' = x) : ConstructibleAt (g ⁻¹' S) x' := by
  induction h with
  | zero hf => exact zero (hf.comp_of_eq ha he)
  | union _ _ h₁ h₂ => exact (h₁ he).union (h₂ he)
  | compl _ ih => exact (ih he).compl
  | congr _ ht ih =>
      rw [← he] at ht
      exact (ih he).congr (ha.continuousAt.tendsto.eventually ht)

end ConstructibleAt

namespace ZerosAt

theorem congr (h : ZerosAt S x) (he : ∀ᶠ y in 𝓝 x, y ∈ S ↔ y ∈ T) : ZerosAt T x := by
  obtain ⟨F, ha, hf⟩ := h
  exact ⟨F, ha, (he.and hf).mono fun _ h => h.1.symm.trans h.2⟩

theorem zero {f : E → ℂ} (hf : AnalyticAt ℂ f x) : ZerosAt {y | f y = 0} x :=
  ⟨{f}, by simpa, by simp⟩

theorem empty : ZerosAt (∅ : Set E) x :=
  (zero (f := fun _ => 1) analyticAt_const).congr (by simp)

theorem inter (hs : ZerosAt S x) (ht : ZerosAt T x) : ZerosAt (S ∩ T) x := by
  classical
  obtain ⟨F, hf, he⟩ := hs
  obtain ⟨G, hg, hk⟩ := ht
  refine ⟨F ∪ G, fun f h => (Finset.mem_union.mp h).elim (hf f) (hg f), ?_⟩
  filter_upwards [he, hk] with y h k
  simp only [mem_inter_iff, Finset.forall_mem_union, h, k]

theorem union (hs : ZerosAt S x) (ht : ZerosAt T x) : ZerosAt (S ∪ T) x := by
  classical
  obtain ⟨F, hf, he⟩ := hs
  obtain ⟨G, hg, hk⟩ := ht
  let p := fun (a : (E → ℂ) × (E → ℂ)) y => a.1 y * a.2 y
  refine ⟨(F ×ˢ G).image p, ?_, ?_⟩
  · rintro _ hh
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
    exact (hf u hu).mul (hg v hv)
  filter_upwards [he, hk] with y h k
  simp only [mem_union, h, k, Finset.forall_mem_image, Prod.forall, Finset.mem_product, p, mul_eq_zero]
  constructor
  · exact fun H u v huv => H.imp (fun h => h u huv.1) (fun h => h v huv.2)
  · intro H
    by_cases ha : ∀ u ∈ F, u y = 0
    · exact .inl ha
    push Not at ha
    obtain ⟨u, hu, hn⟩ := ha
    exact .inr fun v hv => (H u v ⟨hu, hv⟩).resolve_left hn

theorem biUnion {I : Type*} (F : Finset I) (A : I → Set E)
    (h : ∀ i ∈ F, ZerosAt (A i) x) : ZerosAt (⋃ i ∈ F, A i) x := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using (empty (x := x))
  | insert i F hi ih =>
      rw [Finset.set_biUnion_insert]
      exact (h i (by simp)).union (ih (fun j hj => h j (by simp [hj])))

theorem preimage {x' : E'} {g : E' → E} (h : ZerosAt S x)
    (ha : AnalyticAt ℂ g x') (he : g x' = x) : ZerosAt (g ⁻¹' S) x' := by
  classical
  subst x
  obtain ⟨F, hf, hh⟩ := h
  refine ⟨F.image (fun f => f ∘ g), ?_, ?_⟩
  · rintro _ ht
    obtain ⟨f, hF, rfl⟩ := Finset.mem_image.mp ht
    exact (hf f hF).comp ha
  filter_upwards [ha.continuousAt.tendsto.eventually hh] with y hy
  simpa only [mem_preimage, Finset.forall_mem_image, Function.comp_apply] using hy

theorem constructible (h : ZerosAt S x) : ConstructibleAt S x := by
  obtain ⟨F, ha, he⟩ := h
  apply (ConstructibleAt.iInter (fun i : ↥F => ConstructibleAt.zero (ha i i.property))).congr
  filter_upwards [he] with y hy
  simpa only [mem_iInter, mem_setOf_eq, Subtype.forall] using hy.symm

end ZerosAt
end ZilberPink.ComplexGerms
