import ZilberPink.YUSimple
import ZilberPink.YUGenerators

/-!
# Spanning shear directions from a simple kernel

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
