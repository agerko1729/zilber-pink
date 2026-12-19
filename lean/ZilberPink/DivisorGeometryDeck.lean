import ZilberPink.DivisorGeometryCube
import ZilberPink.DivisorGeometryParallel

/-!
# Killing the deck translations by a common power

Only the finitely many coordinate generators need to have
finite order. Their actions on the marking commute.
-/

namespace ZilberPink.Coordinates

open PuncturedCube

variable {d : ℕ}

namespace PuncturedCube

private def periods {Y : Type} (R : logRegion d → Y) : AddSubgroup (Fin d → ℤ) where
  carrier := {a | ∀ t, R (shift a t) = R t}
  zero_mem' t := by rw [shift_zero]
  add_mem' ha hb t := by rw [shift_add,ha,hb]
  neg_mem' {a} ha t := by rw [← ha (shift (-a) t),← shift_add,add_neg_cancel,shift_zero]

theorem exists_period {Y : Type} [Group Y] (R : logRegion d → Y)
    (h : ∀ i : Fin d, ∃ b : Y, IsOfFinOrder b ∧ ∀ t, R (shift (Pi.single i 1) t) = b * R t) :
    ∃ m : ℕ, 0 < m ∧ ∀ (a : Fin d → ℤ) t, R (shift (m • a) t) = R t := by
  classical
  let P := periods R
  have he (i : Fin d) : ∃ n : ℕ, 0 < n ∧ n • Pi.single i 1 ∈ P := by
    obtain ⟨b,hb,h⟩ := h i
    obtain ⟨n,hn,he⟩ := hb.exists_pow_eq_one
    have hh (k : ℕ) (t) : R (shift (k • Pi.single i 1) t) = b ^ k * R t := by
      induction k with
      | zero => rw [zero_smul,shift_zero,pow_zero,one_mul]
      | succ k ih => rw [succ_nsmul',shift_add,h,ih,pow_succ',mul_assoc]
    exact ⟨n,hn,fun t => by rw [hh,he,one_mul]⟩
  choose n hn he using he
  let m := ∏ i, n i
  have hm (i : Fin d) : m • Pi.single i 1 ∈ P := by
    obtain ⟨l,hl⟩ := (show n i ∣ m from Finset.dvd_prod_of_mem n (Finset.mem_univ i))
    rw [hl,mul_comm,mul_smul]
    exact P.nsmul_mem (he i) l
  refine ⟨m,Finset.prod_pos fun i _ => hn i,fun a => ?_⟩
  change m • a ∈ P
  rw [← Finset.univ_sum_single a,Finset.smul_sum]
  apply P.sum_mem
  intro i _
  have h' := P.zsmul_mem (hm i) (a i)
  rw [smul_comm,← Pi.single_smul,smul_eq_mul,mul_one] at h'
  exact h'

end PuncturedCube

namespace Variation

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (F : C(logRegion d,M.Points))

theorem parallelMark_period (hs : ∀ a t, F (shift a t) = F t)
    (ho : ∀ i, IsOfFinOrder (V.parallelMark F (base d) (shift (Pi.single i 1) (base d)))) :
    ∃ m : ℕ, 0 < m ∧ ∀ (a : Fin d → ℤ) t, V.parallelMark F (base d) (shift (m • a) t) = V.parallelMark F (base d) t :=
  exists_period _ fun i => ⟨_,ho i,V.parallelMark_symmetry F (base d) _ (hs _)⟩

end Variation
end ZilberPink.Coordinates
