import ZilberPink.YUSimple
import ZilberPink.YUGenerators

/-!
# Conjugating the kernel translations

Conjugation acts on each column by the kernel
representation when the quotient is fixed. A simple
kernel and separation of quotient vectors by the
realized translations then give all shears.
-/

/-!
## Spanning shear directions from a simple kernel

Suppose a set of realized forward and inverse translations
separates quotient vectors. If its complex linear span is
stable under the simple kernel action, polynomial closure
contains every shear.
-/

namespace ZilberPink.PairedFlags

open Set Coordinates MatrixWords
open scoped Pointwise

variable {m q : ℕ} (π : Vec m →ₗ[ℂ] Vec q)

noncomputable def translateMap : (Fin q → π.ker) →ₗ[ℂ] (Vec q →ₗ[ℂ] Vec m) where
  toFun := translation π
  map_add' x y := by
    refine LinearMap.ext fun v => ?_
    change ∑ i, v i • ((x i).val + (y i).val) = (∑ i, v i • (x i).val) + ∑ i, v i • (y i).val
    simp only [smul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    refine LinearMap.ext fun v => ?_
    change ∑ i, v i • (c • (x i).val) = c • ∑ i, v i • (x i).val
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm ..

theorem translation_ker (x : Fin q → π.ker) : (translation π x).range ≤ π.ker := by
  rintro _ ⟨v,rfl⟩
  change ∑ i, v i • (x i).val ∈ π.ker
  exact π.ker.sum_mem fun i _ => π.ker.smul_mem (v i) (x i).property

variable {S : Set (Mat m)} (h₁ : 1 ∈ S) (hm : S * S ⊆ S)
    (H : Set (Fin q → π.ker))
    (hH : ∀ x ∈ H, LinearMap.toMatrix' (shear π (translation π x)) ∈ affine S ∧
      LinearMap.toMatrix' (shear π (-translation π x)) ∈ affine S)

include h₁ hm hH

theorem hasShears_of_span (ht : Submodule.span ℂ H = ⊤) : HasShears π S := by
  classical
  obtain ⟨b, hb, he, _⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ H
  let k := Module.finrank ℂ (Submodule.span ℂ H)
  let f : Vec k →ₗ[ℂ] (Fin q → π.ker) := {
    toFun := fun t => ∑ i, t i • b i
    map_add' := fun _ _ => by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
    map_smul' := fun _ _ => by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply] }
  have hs : Function.Surjective f := by
    intro v
    have hv : v ∈ Submodule.span ℂ (range b) := by rw [he,ht]; trivial
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).mp hv
  let F : ShearFamily π := {
    d := k
    linear := (translateMap π).comp f
    maps := fun t => translation_ker π (f t)
    onto := fun u hu => by
      obtain ⟨v,hv⟩ := translation_onto π u hu
      obtain ⟨t,rfl⟩ := hs v
      exact ⟨t,hv⟩ }
  apply F.hasShears_of_generators h₁ hm
  intro i
  change Fin k at i
  have hfi : f (Pi.single i 1) = b i := by
    change ∑ j, (Pi.single i 1 : Vec k) j • b j = b i
    simp [Pi.single_apply]
  have hc : F.linear (Pi.single i 1) = translation π (b i) := by
    change translation π (f (Pi.single i 1)) = _
    rw [hfi]
  rw [F.period_eq,F.period_eq,map_neg,hc]
  exact hH _ (hb i)

theorem hasShears_of_simple_span {R : Type*} [Ring R] [Algebra ℂ R] [Module R π.ker]
    [IsScalarTower ℂ R π.ker] [IsSimpleModule R π.ker]
    (hr : ∀ (a : R) x, x ∈ H → a • x ∈ Submodule.span ℂ H)
    (hs : ∀ v : Vec q, (∀ x ∈ H, translation π x v = 0) → v = 0) : HasShears π S := by
  let V := Submodule.span ℂ H
  have ha (a : R) {x : Fin q → π.ker} (hx : x ∈ V) : a • x ∈ V := by
    induction hx using Submodule.span_induction with
    | mem u hu => exact hr a u hu
    | zero => rw [smul_zero]; exact V.zero_mem
    | add _ _ _ _ hu hv => rw [smul_add]; exact V.add_mem hu hv
    | smul c _ _ hu => rw [smul_comm a c]; exact V.smul_mem c hu
  let U : Submodule R (Fin q → π.ker) := {
    carrier := V
    zero_mem' := V.zero_mem
    add_mem' := fun h₁ h₂ => V.add_mem h₁ h₂
    smul_mem' := fun a _ h => ha a h }
  have hu : U = ⊤ := full_of_separates U fun a h => hs a fun x hx => by
    have he := congrArg π.ker.subtype (h x (Submodule.subset_span hx))
    simp only [map_sum,map_smul,map_zero] at he
    exact he
  apply hasShears_of_span π h₁ hm H hH
  exact top_unique fun x _ => show x ∈ U from by rw [hu]; trivial

end ZilberPink.PairedFlags

/-! ## Realizing the shears -/

namespace ZilberPink.PairedFlags

open Set Coordinates MatrixWords
open scoped Pointwise

variable {m q : ℕ} (π : Vec m →ₗ[ℂ] Vec q) (S : Set (Mat m))

def realized : Set (Fin q → π.ker) :=
  {x | LinearMap.toMatrix' (shear π (translation π x)) ∈ affine S ∧
       LinearMap.toMatrix' (shear π (-translation π x)) ∈ affine S}

variable (R : Type*) [Ring R] [Algebra ℂ R] [Module R π.ker] [IsScalarTower ℂ R π.ker]

def kernelActions : Set R :=
  {r | ∃ A ∈ affine S, ∃ B ∈ affine S, A * B = 1 ∧
    (∀ v, π (B.mulVec v) = π v) ∧ ∀ x : π.ker, (r • x).val = A.mulVec x.val}

variable {π S R}

omit [Algebra ℂ R] [IsScalarTower ℂ R π.ker] in
theorem smul_mem_realized (hm : S * S ⊆ S) {r : R} (hr : r ∈ kernelActions π S R)
    {x : Fin q → π.ker} (hx : x ∈ realized π S) : r • x ∈ realized π S := by
  obtain ⟨A,hA,B,hB,hab,hb,ha⟩ := hr
  have hh (v : Vec q) : translation π (r • x) v = A.mulVec (translation π x v) := by
    change (∑ i, v i • (r • x i).val) = A.mulVec (∑ i, v i • (x i).val)
    simp only [Matrix.mulVec_sum,Matrix.mulVec_smul,ha]
  have ht (u v : Vec q →ₗ[ℂ] Vec m) (he : ∀ t, v t = A.mulVec (u t))
      (hu : LinearMap.toMatrix' (shear π u) ∈ affine S) : LinearMap.toMatrix' (shear π v) ∈ affine S := by
    have h : LinearMap.toMatrix' (shear π v) = A * LinearMap.toMatrix' (shear π u) * B := by
      refine Matrix.ext_iff_mulVec.mpr fun t => ?_
      rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec,
        shear_apply,shear_apply,Matrix.mulVec_add,Matrix.mulVec_mulVec,hab,Matrix.one_mulVec,hb,he]
    rw [h]
    exact affine_mono hm (mul_mem_affine (affine_mono hm (mul_mem_affine hA hu)) hB)
  refine ⟨ht _ _ hh hx.1,ht _ _ ?_ hx.2⟩
  intro v
  rw [LinearMap.neg_apply,LinearMap.neg_apply,Matrix.mulVec_neg,hh]

theorem hasShears_of_simple_kernel [IsSimpleModule R π.ker] (h₁ : 1 ∈ S) (hm : S * S ⊆ S)
    (hR : Submodule.span ℂ (kernelActions π S R) = ⊤)
    (hs : ∀ v : Vec q, (∀ x ∈ realized π S, translation π x v = 0) → v = 0) : HasShears π S := by
  refine hasShears_of_simple_span π h₁ hm (realized π S) (fun _ h => h) (R := R) ?_ hs
  intro r x hx
  have hr : r ∈ Submodule.span ℂ (kernelActions π S R) := by rw [hR]; trivial
  let U := Submodule.span ℂ (realized π S)
  induction hr using Submodule.span_induction with
  | mem a ha => exact Submodule.subset_span (smul_mem_realized hm ha hx)
  | zero => rw [zero_smul]; exact U.zero_mem
  | add _ _ _ _ hu hv => rw [add_smul]; exact U.add_mem hu hv
  | smul c _ _ hu => rw [smul_assoc]; exact U.smul_mem c hu

end ZilberPink.PairedFlags
