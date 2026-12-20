import ZilberPink.BKUVectorVisibility

/-!
# A finite size range for the competing Hodge vector

The size of the Hodge vector determines the precision.
At each depth both inputs to the displacement test are bounded.
-/

namespace ZilberPink.Coordinates.Tensor.BKUDetector

open Matrix VectorBox
noncomputable section

variable {r m k L : ℕ} {G : Set (Mat r)} {T : Operator r}

theorem FixedMod.multiple {v : Word r m k → ℤ} (h : FixedMod T L v) (a : ℤ) :
    FixedMod T L (fun i => a * v i) := by
  have eq : integralLift (fun i => a * v i) ℤ_[2] = (a:ℤ_[2]) • integralLift v ℤ_[2] :=
    funext fun i => Int.cast_mul _ _
  intro i
  rw [eq,mulVec_smul]
  simp only [Pi.smul_apply,smul_eq_mul,Int.cast_mul,← mul_sub]
  exact dvd_mul_of_dvd_right (h i) _

def Band (G : Set (Mat r)) (m k L : ℕ) : Prop :=
  let n := width r m k
  ∀ (u v : Word r m k → ℤ) (t : ℕ), 0 < t → t ≤ 2^(n*L) →
    (∀ i, |u i| < (2:ℤ)^(n*L)) → (∀ i, |v i| ≤ (2:ℤ)^(n*(L+1))) →
    (∃ i, (2:ℤ)^(n*L) < |v i|) →
    Fixes G v → Congruent ((n+1)*L) u (fun i => (t:ℤ)*v i) → Fixes G u

private theorem scale {b h n : ℕ} (hn : 0 < n) (hh : 2^(n*b) ≤ h) :
    ∃ L : ℕ, b ≤ L ∧ 2^(n*L) ≤ h ∧ h+1 ≤ 2^(n*(L+1)) := by
  have ha : 1 < (2:ℕ)^n := one_lt_pow₀ (by decide) hn.ne'
  have hb := Nat.le_log_of_pow_le ha ((pow_mul 2 n b) ▸ hh)
  have hc := Nat.pow_log_le_self (2^n) (ne_of_gt ((pow_pos (by decide) _).trans_le hh))
  have hd := Nat.lt_pow_succ_log_self ha h
  refine ⟨_,hb,?_,?_⟩
  · rw [pow_mul]; exact hc
  · rw [pow_mul]; exact hd

private theorem pow_eq (L d : ℕ) : ((2:ℕ)^L)^d = 2^(d*L) := by rw [← pow_mul,mul_comm]

theorem short_of_bands {b : ℕ} (hb : 0 < b) (lift : ∀ L ≥ b, Band G m k L) :
    Short G m k ((2:ℝ)^(width r m k * b)) := by
  let n := width r m k
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨emptyWord r m k⟩
  let S := fixedSpace G m k
  let W := Submodule.span ℚ (VectorBox.small S (2^(n*b)))
  have bounded (h : ℕ) : ∀ v : Word r m k → ℤ, (∀ i, |v i| ≤ h) → rational v ∈ S → rational v ∈ W := by
    induction h with
    | zero =>
      intro v hv hs
      exact Submodule.subset_span ⟨v,hs,fun i => (hv i).trans (by positivity),rfl⟩
    | succ h ih =>
      intro v hv hs
      by_cases small : h+1 ≤ 2^(n*b)
      · exact Submodule.subset_span ⟨v,hs,fun i => (hv i).trans (Nat.cast_le.mpr small),rfl⟩
      obtain ⟨L,hL,low,high⟩ := scale hn (show 2^(n*b) ≤ h by omega)
      by_cases hv' : ∀ i, |v i| ≤ (2:ℤ)^(n*L)
      · exact ih v (fun i => (hv' i).trans (by exact_mod_cast low)) hs
      push Not at hv'
      let a := 2^L
      let d := a^n
      have ha : 2 ≤ a := by
        simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) (hb.trans_le hL)
      have hd : d = 2^(n*L) := pow_eq _ _
      obtain ⟨t,u,z,ht,htd,hu,he⟩ := exists_remainder a (by omega) v
      change t ≤ d at htd
      change ∀ i, |u i| < (d:ℤ) at hu
      change ∀ i, (t:ℤ)*v i = u i + ((a:ℤ)*d)*z i at he
      have hc : Congruent ((n+1)*L) u (fun i => (t:ℤ)*v i) := by
        have eq : (2:ℤ)^((n+1)*L) = (a:ℤ)*d := by
          simp only [a,hd,Nat.cast_pow,Nat.cast_ofNat,add_mul,one_mul,pow_add]
          exact mul_comm _ _
        intro i
        refine ⟨-z i,?_⟩
        simp only [he i,eq]
        ring
      have hsu : rational u ∈ S := by
        apply (rational_mem_fixedSpace _).mpr
        refine lift L hL u v t ht (htd.trans_eq hd) ?_ ?_ hv' ((rational_mem_fixedSpace _).mp hs) hc
        · simpa only [hd,Nat.cast_pow,Nat.cast_ofNat] using hu
        · intro i
          exact (hv i).trans (by exact_mod_cast high)
      have hw := ih u (fun i => (hu i).le.trans (Nat.cast_le.mpr (hd.le.trans low))) hsu
      have pos : 0 < d := ht.trans_le htd
      have eq : (t:ℚ) • rational v = rational u + ((a:ℚ)*d) • rational z := by
        ext i
        change (t:ℚ)*(v i:ℚ) = (u i:ℚ) + ((a:ℚ)*d)*(z i:ℚ)
        exact_mod_cast he i
      have hz : rational z ∈ S := by
        apply (S.smul_mem_iff (show (a:ℚ)*d ≠ 0 by positivity)).mp
        rw [← sub_eq_iff_eq_add'.mpr eq]
        exact S.sub_mem (S.smul_mem _ hs) hsu
      have hz' := ih z (fun i => quotient_bound ha pos htd (hv i) (hu i) (he i)) hz
      apply (W.smul_mem_iff (show (t:ℚ) ≠ 0 by positivity)).mp
      rw [eq]
      exact W.add_mem hw (W.smul_mem _ hz')
  apply short_iff_integer_span.mpr
  intro v hv
  have h (i) : |v i| ≤ (Finset.univ.sup (fun j => (v j).natAbs):ℕ) := by
    rw [← Int.natCast_natAbs]
    exact Nat.cast_le.mpr (Finset.le_sup (f := fun j => (v j).natAbs) (Finset.mem_univ i))
  refine Submodule.span_mono ?_ (bounded _ v h ((rational_mem_fixedSpace _).mpr hv))
  rintro _ ⟨u,hu,hb,rfl⟩
  refine ⟨u,(rational_mem_fixedSpace u).mp hu,fun i => ?_,rfl⟩
  exact_mod_cast hb i

end
end ZilberPink.Coordinates.Tensor.BKUDetector
