import ZilberPink.Spectrum.Batches
import ZilberPink.Spectrum.DirectSum

/-!
# Cost and accuracy of padded batches

Each auxiliary output coordinate has value one. Expanding the
auxiliary inputs and all shared labels uses the remaining rate.
-/

namespace ZilberPink.Spectrum.Raw
open scoped NumberField
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
  {A B : Raw ι K} {m n k j c d q r : ℕ}

theorem batch_count (v : ℝ) (hv : 1 < v)
    (hD : ((Fintype.card B.Index : ℝ)+1)^j ≤ v^d) (hc : (c:ℝ) ≤ v^j) (hr : (r:ℝ) ≤ v^m)
    (hm : m ≤ n) (hk : k ≤ q*j) (hj : j ≤ d) (hq : q*d ≤ n) (he : n+k = m*j) :
    (Fintype.card (Fin r × (Fin m → Fin c) × (B.power k).Index) : ℝ) ≤ (v^4)^n := by
  have ht : k ≤ n := hk.trans ((Nat.mul_le_mul_left q hj).trans hq)
  have hs : (Fintype.card B.Index : ℝ)^k ≤ v^n := calc
    _ ≤ ((Fintype.card B.Index : ℝ)+1)^k := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ ≤ ((Fintype.card B.Index : ℝ)+1)^(j*q) :=
      pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by rwa [mul_comm])
    _ ≤ v^(d*q) := by rw [pow_mul, pow_mul]; exact pow_le_pow_left₀ (by positivity) hD _
    _ ≤ v^n := pow_le_pow_right₀ hv.le (by rwa [mul_comm])
  have hl : (c:ℝ)^m ≤ v^(n+n) := by
    refine (pow_le_pow_left₀ (by positivity) hc m).trans ?_
    rw [←pow_mul, mul_comm, ←he]
    exact pow_le_pow_right₀ hv.le (by omega)
  have ha := hr.trans (pow_le_pow_right₀ hv.le hm)
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, card_power_index,
    Nat.cast_mul, Nat.cast_pow]
  refine (mul_le_mul ha (mul_le_mul hl hs (by positivity) (by positivity))
    (by positivity) (by positivity)).trans_eq ?_
  rw [←pow_add, ←pow_add, ←pow_mul]
  congr 1
  omega

theorem batch_error [Nonempty ι] (E : Fin n ⊕ Fin k ≃ Fin m × Fin j) (z : (A.power k).Index)
    (hz : (A.power k).val z = 1) (a : Fin r → K)
    (L : Fin r → Maps (A.power j) ((diagonal c).times (B.power j)) m)
    (w : ℕ) (he : n+k = m*j)
    (h : ∀ x, Accurate (w*j) m (((A.power j).power m).val x - output a L x))
    (x : (A.power n).Index) :
    Accurate w n ((A.power n).val x -
      ∑ t : Fin r × (Fin m → Fin c) × (B.power k).Index,
        a t.1 * (B.power k).val t.2.2 * response (pullMaps E (L t.1) z t.2.1 t.2.2) x) := by
  have hl : w*n ≤ (w*j)*m := by
    rw [mul_assoc, mul_comm j, ←he]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right n k)
  have hh := (h (batchIndex E x z)).weaken hl
  rw [val_batch, hz, mul_one] at hh
  simpa only [output, response_batch, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc] using hh

end
end ZilberPink.Spectrum.Raw

/-!
## Removing the copy multiplicities from blocked comparisons

Normalize one target entry to one. Pad each large seed group to
a multiple of the batch length. Evaluate the auxiliary outputs
at the normalized entry and expand the auxiliary inputs. Choosing longer groups
makes the exponential rate of this cost arbitrarily small.
-/

namespace ZilberPink.Spectrum
open scoped NumberField
open Tensor
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
  [Field K] [NumberField K]

namespace Raw
variable {A B : Raw ι K}

private theorem batched (hA : ∃ x, A.val x = 1) (hB : ∀ x, ∃ a : 𝓞 K, B.val x = (a:K))
    (h : Asymptotic blocked (ofRaw A) (ofRaw B)) : Blocked A B := by
  intro u hu w b
  let v := Real.sqrt (Real.sqrt u)
  have hv₁ : 1 < Real.sqrt u := by simpa using Real.sqrt_lt_sqrt zero_le_one hu
  have hv : 1 < v := by simpa [v] using Real.sqrt_lt_sqrt zero_le_one hv₁
  have he : v^4 = u := by
    rw [show 4=2*2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (zero_le_one.trans hu.le)]
  obtain ⟨J, hJ⟩ := h v hv
  let j := J+1
  have hj : 0 < j := Nat.succ_pos _
  obtain ⟨c, _, hc, hc'⟩ := hJ j (Nat.le_succ _)
  have hcomp : Blocked (A.power j) ((diagonal c).times (B.power j)) := by
    rw [← blocked_mk, Tensor.times, Tensor.power, Tensor.power, Tensor.diagonal]
    exact hc'
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (((Fintype.card B.Index:ℝ)+1)^j) hv
  let d := max (max j b) t
  have hjd : j ≤ d := (le_max_left j b).trans (le_max_left _ _)
  have hbd : b ≤ d := (le_max_right j b).trans (le_max_left _ _)
  have ht' := ht.le.trans (pow_le_pow_right₀ hv.le (show t ≤ d from le_max_right _ _))
  obtain ⟨l, hl⟩ := power_dyadic B hB
  obtain ⟨D, e, N, F, hF⟩ := hcomp v hv (w*j) (3*d)
  refine ⟨D*j, e+l, max d (N*j), F, fun n hn s hs hs' => ?_⟩
  obtain ⟨P, hP, hg⟩ := Blocks.intervals (hj.trans_le hjd) (by omega) s hs
    (fun t ht => (hs' t ht).trans hbd)
  have hq : P.q*d ≤ n := by
    have hs' : ∑ t, P.length t = n := by simpa [Fintype.card_sigma] using Fintype.card_congr P.pos
    simpa [hs'] using Finset.sum_le_sum (s := Finset.univ) (fun t _ => (hg t).1)
  obtain ⟨k, m, hm, hk, hkm, Q, E, hQ, hE⟩ := batch_layout ι K P hj
  have hk' := hk.trans ((Nat.mul_le_mul_left _ hjd).trans hq)
  have hN : N ≤ m := by
    by_contra! h'
    have := Nat.mul_lt_mul_of_pos_right h' hj
    omega
  obtain ⟨r, a, L, hr, ha, hL, herr⟩ := hF m hN Q.seeds Q.seeds_partition
    (Q.seeds_size (hQ _ (fun t => (hg t).2)))
  obtain ⟨z, hz⟩ := hA
  let z' : (A.power k).Index := fun i _ => z i
  have hz' : (A.power k).val z' = 1 := by simp [Raw.power, z', hz]
  let I := Fin r × (Fin m → Fin c) × (B.power k).Index
  have hcount : (Fintype.card I : ℝ) ≤ u^n := by
    rw [← he]
    exact batch_count v hv ht' hc.le hr hm hk hjd hq hkm
  refine blocked_test (fun t : I => a t.1 * (B.power k).val t.2.2)
    (fun t => pullMaps E (L t.1) z' t.2.1 t.2.2) hcount (fun t => ?_)
    (fun t => hE _ _ _ _ hP (hL _) _ _ _) (batch_error E z' hz' a L w hkm herr)
  exact ((ha _).weaken (Nat.mul_le_mul_left e hm)).mul ((hl _ _).weaken (Nat.mul_le_mul_left l hk'))

end Raw

namespace Tensor
local notation "T" => Tensor ι K

theorem blocked_of_asymptotic {a b : T} (h : Asymptotic blocked a b) : blocked a b := by
  by_cases ha : a = 0
  · rw [ha]; exact bounded_blocked.zero b
  obtain ⟨X, rfl, _⟩ := integral_rep a
  obtain ⟨B, rfl, hB⟩ := integral_rep b
  obtain ⟨A, hX, hA⟩ := X.unit_rep ((nonzero_iff X).mp ha)
  rw [eq_iff.mpr hX] at h ⊢
  exact Raw.batched hA hB h

/-- Blocked comparison is characterized by its monotone homomorphisms.
This includes the zero tensor on either side. -/
theorem blocked_iff {a b : T} :
    blocked a b ↔ ∀ f : T →+* ℝ, MonotoneMap blocked f → f a ≤ f b := by
  refine ⟨fun h _ hf => hf _ _ h, fun h => ?_⟩
  by_cases ha : a = 0
  · rw [ha]; exact bounded_blocked.zero _
  have hb : b ≠ 0 := by
    obtain ⟨f, hf⟩ := exists_modular (ι := ι) (K := K)
    have hl := (hf _ _ (bounded_blocked.one ha)).trans (h f hf)
    intro he
    rw [he, map_zero, map_one] at hl
    exact zero_lt_one.not_ge hl
  exact blocked_of_asymptotic ((bounded_blocked.asymptotic_iff (bounded_blocked.one hb)).mpr h)

end Tensor

theorem Raw.blocked_iff {A B : Raw ι K} :
    A.Blocked B ↔ ∀ f : Tensor ι K →+* ℝ, MonotoneMap blocked f → f (ofRaw A) ≤ f (ofRaw B) :=
  Tensor.blocked_iff (a := ofRaw A) (b := ofRaw B)

end
end ZilberPink.Spectrum
