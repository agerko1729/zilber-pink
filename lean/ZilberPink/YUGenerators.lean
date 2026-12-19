import ZilberPink.YUShears

/-!
# A finite monodromy test for shear families

For a multiplicative set containing the identity, it
suffices to test the forward and backward translations
in each parameter direction in its polynomial closure.
-/

namespace ZilberPink.PairedFlags.ShearFamily

open Set Coordinates MatrixWords
open scoped Pointwise

variable {m q : ℕ} {π : Vec m →ₗ[ℂ] Vec q} (F : ShearFamily π) {S : Set (Mat m)}
    (h₁ : 1 ∈ S) (hm : S * S ⊆ S)

def translationGroup : AddSubgroup (Vec F.d) where
  carrier := {t | F.period t ∈ affine S ∧ F.period (-t) ∈ affine S}
  zero_mem' := by simpa only [Set.mem_setOf_eq,neg_zero,period_zero,and_self] using subset_affine S h₁
  add_mem' := by
    intro t u ht hu
    change F.period (t+u) ∈ affine S ∧ F.period (-(t+u)) ∈ affine S
    rw [neg_add_rev,period_add,period_add]
    exact ⟨affine_mono hm (mul_mem_affine ht.1 hu.1), affine_mono hm (mul_mem_affine hu.2 ht.2)⟩
  neg_mem' := by intro t ht; exact ⟨ht.2,by rw [neg_neg]; exact ht.1⟩

include h₁ hm

theorem hasShears_of_generators
    (h : ∀ i : Fin F.d, F.period (Pi.single i 1) ∈ affine S ∧ F.period (-Pi.single i 1) ∈ affine S) :
    HasShears π S := by
  apply F.hasShears
  intro t ht
  let H := F.translationGroup h₁ hm
  suffices hx : t ∈ H from hx.1
  have he : t = ∑ j : Fin F.d, t j • Pi.single j (1 : ℂ) := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [he]
  apply H.sum_mem
  intro i _
  obtain ⟨n,hn⟩ := ht i (mem_univ i)
  change (n : ℂ) = t i at hn
  rw [← hn,Int.cast_smul_eq_zsmul]
  exact H.zsmul_mem (h i) n

end ZilberPink.PairedFlags.ShearFamily
