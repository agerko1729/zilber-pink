import ZilberPink.MixedCuspTower

/-!
# Strings adapted to an entire tower

Each vector satisfying the weight bounds for nested faces is a
linear combination of iterates of the smallest face logarithm.
The seed vectors may be taken real, killed at the stated length,
and with all remaining weight bounds shifted by twice the iterate.
-/

namespace ZilberPink.Coordinates.JointCusp.FaceSystem

open Matrix WeightEstimate Set

variable {r k : ℕ} {N : Fin k → Mat r} (D : FaceSystem N)
    {I : Finset (Fin k)} {T : List (Finset (Fin k))} {a : Finset (Fin k) → ℤ} {S : Submodule ℂ (Vec r)}

theorem strings (h : (I::T).Pairwise (· ⊆ ·))
    (hs : ∀ (l n : ℕ), n ≤ l → (l:ℤ)-2*n ≤ a I → ∀ v ∈ D.intersection T (fun J => a J+2*n),
      ((face N I)^(l+1)).mulVec v = 0 → ((face N I)^n).mulVec v ∈ S) : D.intersection (I::T) a ≤ S := by
  intro x hx
  rw [intersection_cons] at hx
  obtain ⟨hi,ht⟩ := List.pairwise_cons.mp h
  let E := D.chains I
  rw [← D.cuts_id hx.2,← E.B.sum_repr x,map_sum]
  refine S.sum_mem fun s _ => ?_
  by_cases hg : E.grade s ≤ a I
  · rw [map_smul,E.basis_eq,cuts_power _ hi]
    exact S.smul_mem _ (hs _ _ (Nat.le_of_lt_succ s.2.isLt) hg _ (D.cuts_mem ht _) (D.cuts_killed hi _ (E.nil _)))
  rw [← Module.Basis.coord_apply,(E.mem_level _ _).mp hx.1 _ (lt_of_not_ge hg),zero_smul,map_zero]
  exact S.zero_mem

theorem intersection_star (hn : Logs N) {v : Vec r} (hv : v ∈ D.intersection T a) : star v ∈ D.intersection T a := by
  rw [mem_intersection] at hv ⊢
  exact fun J hJ => SplitLimit.level_star (D.chains J) (hn.rational_ray _ (starRingAut (R := ℂ))) (hv J hJ)

private theorem real_span {U V : Submodule ℂ (Vec r)} (hr : ∀ v ∈ U, star v ∈ U)
    (hv : ∀ v ∈ U, star v = v → v ∈ V) : U ≤ V := by
  intro x hx
  have hi := hr x hx
  have hs := hv _ (U.add_mem hx hi) (by rw [star_add,star_star,add_comm])
  have ht := hv _ (U.smul_mem Complex.I (U.sub_mem hx hi)) (by
    rw [star_smul,star_sub,star_star,Complex.star_def,Complex.conj_I,neg_smul,← smul_neg,neg_sub])
  have hh := V.add_mem hs ((V.smul_mem_iff Complex.I_ne_zero).mp ht)
  rw [show x + star x + (x - star x) = (2:ℂ) • x by module] at hh
  exact (V.smul_mem_iff (by norm_num : (2:ℂ) ≠ 0)).mp hh

theorem real_strings (hn : Logs N) (h : (I::T).Pairwise (· ⊆ ·))
    (hs : ∀ (l n : ℕ), n ≤ l → (l:ℤ)-2*n ≤ a I → ∀ v ∈ D.intersection T (fun J => a J+2*n),
      star v = v → ((face N I)^(l+1)).mulVec v = 0 → ((face N I)^n).mulVec v ∈ S) : D.intersection (I::T) a ≤ S := by
  refine D.strings h fun l n hl hg v hv hk => ?_
  let U := D.intersection T (fun J => a J+2*n) ⊓ ((face N I)^(l+1)).mulVecLin.ker
  let V := S.comap ((face N I)^n).mulVecLin
  have hi : U ≤ V := by
    refine real_span ?_ fun x hx he => hs l n hl hg x hx.1 he hx.2
    rintro x ⟨hx,hk⟩
    refine ⟨D.intersection_star hn hx,?_⟩
    change ((face N I)^(l+1)).mulVec x = 0 at hk
    change ((face N I)^(l+1)).mulVec (star x) = 0
    have hr : (face N I).map (starRingEnd ℂ) = face N I := hn.rational_ray _ (starRingAut (R := ℂ))
    rw [← star_action (real_pow hr _),hk,star_zero]
  exact hi ⟨hv,hk⟩

end ZilberPink.Coordinates.JointCusp.FaceSystem
