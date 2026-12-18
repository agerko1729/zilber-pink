import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import ZilberPink.MatrixWords

/-!
# Bounded generation up to affine closure

Each factor contains the identity and has prime vanishing
ideal. Adding a factor on the left either leaves the closure
unchanged or strictly reduces the height of this ideal. When
no factor reduces it, the closure contains every word.
-/

namespace ZilberPink.Coordinates.MatrixWords

open Set
open scoped Pointwise

variable {r : ℕ} {ι : Type*} {S T : Set (Mat r)} {G : ι → Set (Mat r)}

theorem vanishing_ne_top (hS : S.Nonempty) : vanishing S ≠ ⊤ := by
  obtain ⟨A, hA⟩ := hS
  intro h
  have hm : (1 : Pol r) ∈ vanishing S := by rw [h]; trivial
  exact one_ne_zero ((map_one (eval A)).symm.trans ((mem_vanishing _).mp hm A hA))

private theorem witness {p : Pol r} (h : p ∉ vanishing S) : ∃ A ∈ S, eval A p ≠ 0 := by
  rw [mem_vanishing] at h
  push Not at h
  exact h

theorem common_point (hs : (vanishing S).IsPrime) {p q : Pol r}
    {A B : Mat r} (hA : A ∈ S) (hB : B ∈ S) (hp : eval A p ≠ 0) (hq : eval B q ≠ 0) :
    ∃ U ∈ S, eval U p ≠ 0 ∧ eval U q ≠ 0 := by
  have hp' : p ∉ vanishing S := fun h => hp ((mem_vanishing _).mp h A hA)
  have hq' : q ∉ vanishing S := fun h => hq ((mem_vanishing _).mp h B hB)
  obtain ⟨U, hU, he⟩ := witness (hs.mul_notMem hp' hq')
  rw [map_mul, mul_ne_zero_iff] at he
  exact ⟨U, hU, he⟩

theorem prime_mul (hS : (vanishing S).IsPrime) (hT : (vanishing T).IsPrime) :
    (vanishing (S * T)).IsPrime := by
  constructor
  · obtain ⟨A, hA, _⟩ := witness hS.one_notMem
    obtain ⟨B, hB, _⟩ := witness hT.one_notMem
    exact vanishing_ne_top ⟨A * B, mul_mem_mul hA hB⟩
  · intro p q hpq
    by_contra! hn
    obtain ⟨_, ⟨A, hA, B, hB, rfl⟩, hp⟩ := witness hn.1
    obtain ⟨_, ⟨C, hC, D, hD, rfl⟩, hq⟩ := witness hn.2
    obtain ⟨p', he⟩ := pull_right B p
    obtain ⟨q', hf⟩ := pull_right D q
    obtain ⟨U, hU, hu, hv⟩ := common_point hS hA hC ((he A).symm ▸ hp) ((hf C).symm ▸ hq)
    rw [he] at hu
    rw [hf] at hv
    obtain ⟨p'', he⟩ := pull_left U p
    obtain ⟨q'', hf⟩ := pull_left U q
    obtain ⟨V, hV, hu, hv⟩ := common_point hT hB hD ((he B).symm ▸ hu) ((hf D).symm ▸ hv)
    rw [he] at hu
    rw [hf] at hv
    have he := (mem_vanishing _).mp hpq (U * V) (mul_mem_mul hU hV)
    rw [map_mul] at he
    exact mul_ne_zero hu hv he

theorem prime_word (hp : ∀ i, (vanishing (G i)).IsPrime) (l : List ι) :
    (vanishing (word G l)).IsPrime := by
  induction l with
  | nil =>
    have he : vanishing (word G []) = RingHom.ker (eval (1 : Mat r)) := by
      ext p
      simp [mem_vanishing, word, RingHom.mem_ker]
    rw [he]
    exact RingHom.ker_isPrime _
  | cons i l ih => exact prime_mul (hp i) ih

private theorem height_bound (P : PrimeSpectrum (Pol r)) : Order.height P ≤ (↑(r * r) : ℕ∞) := by
  have hd : Order.krullDim (PrimeSpectrum (Pol r)) = (↑(↑(r * r) : ℕ∞) : WithBot ℕ∞) := by
    change ringKrullDim (MvPolynomial (Fin r × Fin r) ℂ) = (↑(r * r) : WithBot ℕ∞)
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
      Nat.card_prod, Nat.card_fin, zero_add]
  rw [Order.krullDim_eq_iSup_height_add_coheight_of_nonempty] at hd
  have h := (le_iSup (fun Q : PrimeSpectrum (Pol r) => Order.height Q + Order.coheight Q) P).trans_eq
    (WithBot.coe_eq_coe.mp hd)
  exact le_self_add.trans h

theorem one_mem_word (h : ∀ i, 1 ∈ G i) (l : List ι) : 1 ∈ word G l := by
  induction l with
  | nil => rfl
  | cons i l ih => exact ⟨1, h i, 1, ih, mul_one _⟩

theorem exists_bounded_word (h₁ : ∀ i, 1 ∈ G i) (hp : ∀ i, (vanishing (G i)).IsPrime) :
    ∃ l, l.length ≤ r * r ∧ affine (word G l) = affine (products G) := by
  classical
  let P (l : List ι) : PrimeSpectrum (Pol r) := ⟨_, prime_word hp l⟩
  let d := fun l => (Order.height (P l)).toNat
  have hb (l) : Order.height (P l) < ⊤ := (height_bound _).trans_lt (ENat.coe_lt_top _)
  have he : ∃ n, ∃ l, d l = n ∧ l.length + n ≤ r * r := by
    refine ⟨d [], [], rfl, ?_⟩
    rw [List.length_nil, zero_add]
    exact ENat.toNat_le_of_le_coe (height_bound _)
  obtain ⟨l, hd, hl⟩ := Nat.find_spec he
  have hs (i) : affine (word G (i :: l)) ⊆ affine (word G l) := by
    apply affine_subset
    apply vanishing_le_iff.mp
    by_contra h
    have ht : P (i :: l) < P l := by
      refine lt_iff_le_not_ge.mpr ⟨vanishing_le_iff.mpr ?_, h⟩
      exact fun T hT => subset_affine _ ⟨1, h₁ i, T, hT, one_mul _⟩
    have ht' : d (i :: l) < d l := by
      apply (Nat.cast_lt (α := ℕ∞)).mp
      simp only [d, ENat.coe_toNat (hb _).ne]
      exact Order.height_strictMono ht (hb _)
    apply Nat.find_min he (ht'.trans_eq hd)
    exact ⟨i :: l, rfl, by rw [List.length_cons]; omega⟩
  refine ⟨l, by omega, Subset.antisymm (affine_mono (subset_iUnion _ l)) (affine_subset ?_)⟩
  apply iUnion_subset
  intro k
  induction k with
  | nil => exact singleton_subset_iff.mpr (subset_affine _ (one_mem_word h₁ l))
  | cons i k ih =>
    rintro _ ⟨A, hA, B, hB, rfl⟩
    exact hs i (mul_mem_affine (subset_affine _ hA) (ih hB))

end ZilberPink.Coordinates.MatrixWords
