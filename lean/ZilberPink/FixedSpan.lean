import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Analysis.Complex.Basic

/-!
# Descent of complex subspaces by finite support

In a subspace invariant under field automorphisms, normalize a
nonzero entry of a vector to one. Either the normalized vector is
fixed, or a conjugate difference has strictly smaller support. In
the second case, eliminate one other entry using that difference.
-/

namespace ZilberPink.FixedSpan

variable {I J : Type}

/-- Entrywise invariance under every abstract field automorphism. -/
def Fixed (v : Matrix I J ℂ) : Prop := ∀ σ : ℂ ≃+* ℂ, v.map σ = v

/-- A finite set containing the support of a matrix. -/
def Supported (S : Finset (I × J)) (v : Matrix I J ℂ) : Prop :=
  ∀ i j, (i, j) ∉ S → v i j = 0

private theorem Supported.erase [DecidableEq I] [DecidableEq J] {v : Matrix I J ℂ}
    {S : Finset (I × J)} (h : Supported S v) {i : I} {j : J} (he : v i j = 0) :
    Supported (S.erase (i, j)) v := by
  intro a b hn
  by_cases heq : (a, b) = (i, j)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact he
  · exact h a b (fun hx => hn (Finset.mem_erase.mpr ⟨heq, hx⟩))

private theorem exists_entry {v : Matrix I J ℂ} (hv : v ≠ 0) : ∃ i j, v i j ≠ 0 := by
  by_contra! he
  exact hv (Matrix.ext fun i j => he i j)

variable [Fintype I] [Fintype J] (U : Submodule ℂ (Matrix I J ℂ))

theorem span_fixed (hU : ∀ (σ : ℂ ≃+* ℂ) v, v ∈ U → v.map σ ∈ U) :
    Submodule.span ℂ {v | v ∈ U ∧ Fixed v} = U := by
  classical
  let W := Submodule.span ℂ {v | v ∈ U ∧ Fixed v}
  have h (S : Finset (I × J)) : ∀ v ∈ U, Supported S v → v ∈ W := by
    induction S using Finset.strongInduction with
    | H S ih =>
      intro v hv hs
      by_cases hz : v = 0
      · rw [hz]
        exact W.zero_mem
      obtain ⟨i, j, hij⟩ := exists_entry hz
      have hm : (i, j) ∈ S := by by_contra h; exact hij (hs i j h)
      let u := (v i j)⁻¹ • v
      have hu : u ∈ U := U.smul_mem _ hv
      have hs' : Supported S u := by
        intro a b hh
        simp [u, hs a b hh]
      have he : u i j = 1 := inv_mul_cancel₀ hij
      suffices hu' : u ∈ W by
        simpa only [u, smul_smul, mul_inv_cancel₀ hij, one_smul] using W.smul_mem (v i j) hu'
      by_cases hf : Fixed u
      · exact Submodule.subset_span ⟨hu, hf⟩
      unfold Fixed at hf
      push Not at hf
      obtain ⟨σ, hσ⟩ := hf
      let w := u.map σ - u
      have hw : w ∈ U := U.sub_mem (hU σ u hu) hu
      have hwne : w ≠ 0 := sub_ne_zero.mpr hσ
      have hws : Supported S w := by
        intro a b hh
        simp [w, hs' a b hh]
      have hwi : w i j = 0 := by simp [w, he]
      have hw' := ih _ (Finset.erase_ssubset hm) w hw (hws.erase hwi)
      obtain ⟨a, b, hab⟩ := exists_entry hwne
      have hm' : (a, b) ∈ S := by by_contra h; exact hab (hws a b h)
      let c := u a b / w a b
      let z := u - c • w
      have hzU : z ∈ U := U.sub_mem hu (U.smul_mem c hw)
      have hzs : Supported S z := by
        intro l k hh
        simp [z, hs' l k hh, hws l k hh]
      have hz' : z a b = 0 := by simp [z, c, hab]
      have hzW := ih _ (Finset.erase_ssubset hm') z hzU (hzs.erase hz')
      simpa only [z, sub_add_cancel] using W.add_mem hzW (W.smul_mem c hw')
  exact le_antisymm (Submodule.span_le.mpr (fun _ hv => hv.1))
    (fun v hv => h Finset.univ v hv (by simp [Supported]))

end ZilberPink.FixedSpan
