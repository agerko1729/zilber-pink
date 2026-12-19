import ZilberPink.CMSheets
import ZilberPink.CMParameter

/-!
# Permuting triangular representatives by conjugating roots of unity
-/

namespace ZilberPink.Legendre.CM

open Function
noncomputable section

variable {N : ℕ} (hN : 0 < N) (σ : ℂ ≃+* ℂ)

private theorem primitive_square {d : ℕ} (hd : 0 < d) : IsPrimitiveRoot (Q d 1^2) d := by
  simpa using (Q_root hd).pow_of_dvd (by decide : 2 ≠ 0) (dvd_mul_right 2 d)

def Rep.phase (A : Rep N) := (Q A.triple.2.2 1^2)^A.triple.2.1

include hN in
theorem Rep.triple_prop (A : Rep N) :
    A.triple.1*A.triple.2.2 = N ∧ A.triple.2.1 < A.triple.2.2 :=
  (mem_triangularIndices hN _).mp (Finset.mem_image.mpr ⟨A,Finset.mem_univ _,rfl⟩)

include hN in
private theorem exists_conjugate (A : Rep N) : ∃ B : Rep N,
    B.triple.1 = A.triple.1 ∧ B.triple.2.2 = A.triple.2.2 ∧ B.phase = σ A.phase := by
  obtain ⟨ha,hb⟩ := A.triple_prop hN
  let d := A.triple.2.2
  have hd : 0 < d := Nat.zero_le _ |>.trans_lt hb
  haveI : NeZero d := ⟨hd.ne'⟩
  have hp := primitive_square hd
  have hq : (σ A.phase)^d = 1 := by
    rw [← map_pow,Rep.phase,pow_right_comm, hp.pow_eq_one,one_pow,map_one]
  obtain ⟨c,hc,he⟩ := hp.eq_pow_of_pow_eq_one hq
  have ht := (mem_triangularIndices hN (A.triple.1,c,d)).mpr ⟨ha,hc⟩
  obtain ⟨B,_,hB⟩ := Finset.mem_image.mp ht
  refine ⟨B,by rw [hB],by rw [hB],?_⟩
  rw [Rep.phase,hB]
  exact he

include hN in
theorem Rep.galois_perm : ∃ e : Equiv.Perm (Rep N), ∀ A,
    (e A).triple.1 = A.triple.1 ∧ (e A).triple.2.2 = A.triple.2.2 ∧ (e A).phase = σ A.phase := by
  choose e he using exists_conjugate hN σ
  have hi : Injective e := by
    intro A B h
    have h₁ : A.triple.1 = B.triple.1 := by rw [← (he A).1,← (he B).1,h]
    have h₂ : A.triple.2.2 = B.triple.2.2 := by rw [← (he A).2.1,← (he B).2.1,h]
    have h₃ : A.phase = B.phase := by
      apply σ.injective
      rw [← (he A).2.2,← (he B).2.2,h]
    unfold phase at h₃
    rw [h₂] at h₃
    have ha := (A.triple_prop hN).2
    have hb := (B.triple_prop hN).2
    rw [h₂] at ha
    have ht := (primitive_square (lt_of_le_of_lt (Nat.zero_le _) hb)).pow_inj ha hb h₃
    exact triple_injective hN (Prod.ext h₁ (Prod.ext ht h₂))
  exact ⟨Equiv.ofBijective e ⟨hi,Finite.surjective_of_injective hi⟩,he⟩

end
end ZilberPink.Legendre.CM
