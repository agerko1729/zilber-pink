import ZilberPink.YRClosure
import ZilberPink.AVSEigenvalue
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Testing the unipotent kernel on individual quotient vectors

Suppose the kernel is a simple module. An invariant family
of translations from the quotient into the kernel contains
every translation if it separates quotient vectors.
-/

namespace ZilberPink.PairedFlags

open Set Coordinates MatrixWords

variable {R J : Type*} [Ring R] [Algebra ℂ R] [AddCommGroup J] [Module ℂ J] [Module R J]
    [IsScalarTower ℂ R J] [FiniteDimensional ℂ J] [IsSimpleModule R J]

private theorem scalar_of_simple (f : Module.End R J) : ∃ a : ℂ, ∀ x, f x = a • x := by
  haveI := IsSimpleModule.nontrivial R J
  let g : Module.End ℂ J := f.restrictScalars ℂ
  obtain ⟨a,ha⟩ := g.exists_eigenvalue
  obtain ⟨v,hv⟩ := ha.exists_hasEigenvector
  have he : f v = a • v := hv.apply_eq_smul
  refine ⟨a,fun x => ?_⟩
  obtain ⟨r,hr⟩ := IsSimpleModule.toSpanSingleton_surjective R hv.2 x
  change r • v = x at hr
  rw [← hr,map_smul,he,smul_comm]

theorem full_of_separates {q : ℕ} (U : Submodule R (Fin q → J))
    (h : ∀ a : Vec q, (∀ x ∈ U, ∑ i, a i • x i = 0) → a = 0) : U = ⊤ := by
  classical
  obtain ⟨p,hp⟩ := IsSemisimpleModule.extension_property U.subtype Subtype.val_injective LinearMap.id
  let P := LinearMap.id - U.subtype.comp p
  have hz (x : Fin q → J) (hx : x ∈ U) : P x = 0 := by
    change x - (p x).val = 0
    exact sub_eq_zero.mpr (congrArg Subtype.val (LinearMap.congr_fun hp ⟨x,hx⟩)).symm
  have he (i : Fin q) (x : Fin q → J) : P x i = 0 := by
    let f (j : Fin q) := (LinearMap.proj i).comp (P.comp (LinearMap.single R (fun _ : Fin q => J) j))
    choose a ha using fun j => scalar_of_simple (f j)
    have hm (v : Fin q → J) : P v i = ∑ j, a j • v j := by
      have hh : v = ∑ j, Pi.single j (v j) := by ext k; simp [Finset.sum_apply,Pi.single_apply]
      conv_lhs => rw [hh,map_sum,Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => ha j (v j)
    have hn : a = 0 := h a fun v hv => by rw [← hm,hz v hv]; rfl
    simp [hm,hn]
  apply top_unique
  intro x _
  have hc : x - (p x).val = 0 := funext fun i => he i x
  rw [sub_eq_zero.mp hc]
  exact (p x).property

variable {m q : ℕ} (π : Vec m →ₗ[ℂ] Vec q)

noncomputable def translation (x : Fin q → π.ker) : Vec q →ₗ[ℂ] Vec m where
  toFun v := ∑ i, v i • (x i).val
  map_add' _ _ := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply]

theorem translation_onto (u : Vec q →ₗ[ℂ] Vec m) (hu : u.range ≤ π.ker) :
    ∃ x, translation π x = u := by
  let x := fun i : Fin q => (⟨u (Pi.single i 1),hu ⟨_,rfl⟩⟩ : π.ker)
  refine ⟨x, LinearMap.ext fun v => ?_⟩
  have he : v = ∑ i : Fin q, v i • Pi.single i (1 : ℂ) := by ext j; simp [Finset.sum_apply,Pi.single_apply]
  conv_rhs => rw [he,map_sum]
  simp only [map_smul]
  rfl

theorem hasShears_of_separates [Module R π.ker] [IsScalarTower ℂ R π.ker] [IsSimpleModule R π.ker]
    {S : Set (Mat m)} (U : Submodule R (Fin q → π.ker))
    (hU : ∀ x ∈ U, LinearMap.toMatrix' (shear π (translation π x)) ∈ frameClosure S)
    (h : ∀ a : Vec q, (∀ x ∈ U, translation π x a = 0) → a = 0) : HasShears π S := by
  have ht : U = ⊤ := full_of_separates U fun a ha => h a fun x hx => by
    have he := congrArg π.ker.subtype (ha x hx)
    simp only [map_sum,map_smul,map_zero] at he
    exact he
  intro u hu
  obtain ⟨x,rfl⟩ := translation_onto π u hu
  exact hU x (by rw [ht]; trivial)

end ZilberPink.PairedFlags
