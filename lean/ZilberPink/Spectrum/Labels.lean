import ZilberPink.Spectrum.Determinant
import ZilberPink.Spectrum.Composition
import ZilberPink.Spectrum.IntegralMaps

/-!
# Flattening a sum of images of a diagonal power

One leg supplies the row of the flattening and the remaining legs
share a column label. A linear combination of r local images of
a diagonal power factors through the set of pairs consisting of an
image index and a word in the diagonal's labels.
-/

namespace ZilberPink.Spectrum.Raw
open private diagonal_entry from ZilberPink.Spectrum.Semiring
open private sum_image from ZilberPink.Spectrum.Restriction
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K] {n m h r : ℕ}

theorem diagonal_power_entry [Nontrivial ι] (p : ι) (x y : Fin n → Fin m) :
    ((diagonal m : Raw ι K).power n).val (fun i => if i = p then x else y) =
      if x = y then 1 else 0 := by
  change (∏ j, (diagonal m : Raw ι K).val (fun i => (if i = p then x else y) j)) = _
  simp only [ite_apply]
  trans ∏ j, if x j = y j then (1 : K) else 0
  · exact Finset.prod_congr rfl fun j _ => diagonal_entry p (x j) (y j)
  simp only [Fintype.prod_boole, ← funext_iff]

theorem eval_diagonal_power (l : ι → (Fin n → Fin h) → K) :
    ((diagonal h : Raw ι K).power n).eval l = ∑ z, ∏ i, l i z := by
  classical
  have he (x : ι → Fin n → Fin h) :
      ((diagonal h : Raw ι K).power n).val x = ∑ z, if (fun _ => z) = x then 1 else 0 := by
    simp only [power, diagonal, Fintype.prod_sum, Fintype.prod_boole]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [funext_iff]
    congr 1
    exact propext forall_comm
  let f : (Fin n → Fin h) → ι → Fin n → Fin h := fun z _ => z
  let g (x : ι → Fin n → Fin h) := ∏ i, l i (x i)
  change ∑ x, g x * ((diagonal h : Raw ι K).power n).val x = _
  simp_rw [he]
  change ∑ x, g x * (∑ z, if f z = x then 1 else 0) = _
  rw [sum_image]
  simp only [mul_one]
  rfl

theorem diagonal_power_rank (p : ι) (a : Fin r → K)
    (M : Fin r → ι → (Fin n → Fin m) → (Fin n → Fin h) → K) :
    Matrix.rank (Matrix.of (fun x y : Fin n → Fin m =>
      ∑ j, a j * ((diagonal h : Raw ι K).power n).eval
        (fun i z => M j i (if i = p then x else y) z))) ≤ r * h^n := by
  classical
  let L : Matrix (Fin n → Fin m) (Fin r × (Fin n → Fin h)) K :=
    fun x b => a b.1 * M b.1 p x b.2
  let R : Matrix (Fin r × (Fin n → Fin h)) (Fin n → Fin m) K :=
    fun b y => ∏ i ∈ Finset.univ.erase p, M b.1 i y b.2
  have he : Matrix.of (fun x y : Fin n → Fin m =>
      ∑ j, a j * ((diagonal h : Raw ι K).power n).eval
        (fun i z => M j i (if i = p then x else y) z)) = L * R := by
    ext x y
    rw [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_diagonal_power, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p)]
    simp only [L, R, ← mul_assoc]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [if_neg (Finset.mem_erase.mp hi).1]
  rw [he]
  have hr := (Matrix.rank_mul_le_left L R).trans L.rank_le_card_width
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using hr

end
end ZilberPink.Spectrum.Raw

/-!
## Shared labels under blocked comparison

Removing the small error from the discrepancy leaves a multiple
of two in the ring of integers. The corrected matrix thus has
a conjugate determinant of norm at least one. If there were
fewer shared labels at the input, the exponential rank gap
would make every conjugate determinant small.
-/

namespace ZilberPink.Spectrum.Raw
open scoped NumberField
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

private theorem accurate_rank {β : Type*} [Fintype β] [DecidableEq β]
    (M : Matrix β β K) {w n r H : ℕ} (hw : 0 < w*n) (hr : M.rank ≤ r)
    (hM : ∀ (σ : K →+* ℂ) i j, ‖σ (M i j)‖ ≤ 2^(H*n))
    (he : ∀ i j, Accurate w n ((1-M) i j)) :
    1 ≤ (2*(Fintype.card β:ℝ))^(Fintype.card β) * ((2:ℝ)^(H*n))^r *
      (((2:ℝ)^(w*n))⁻¹)^(Fintype.card β - r) := by
  choose a ha using he
  let E : Matrix β β K := fun i j => (1-M) i j - 2^(w*n) * (a i j:K)
  have hd (i j : β) : ∃ z : 𝓞 K, (1 - (M + E)) i j = 2 * (z : K) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
    refine ⟨2^k * a i j, ?_⟩
    change (1:Matrix β β K) i j - (M i j + E i j) =
      2 * (algebraMap (𝓞 K) K) (2^k * a i j)
    rw [map_mul, map_pow, map_ofNat]
    change _ - (_ + (_ - _ - 2^(w*n) * (a i j:K))) = 2 * (2^k * (a i j:K))
    rw [hk, pow_succ']
    ring
  obtain ⟨σ, hσ⟩ := det_large_of_even_difference (M+E) hd
  have hpow (k : ℕ) : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  exact hσ.trans (det_perturb M E σ hr (hpow _) (by positivity)
    (inv_le_one_of_one_le₀ (hpow _)) (hM σ) (fun i j => ha i j σ))

private theorem seeds (n : ℕ) :
    ∃ s : List (List (Fin n)), Partition s ∧ ∀ t ∈ s, t.length ≤ 1 := by
  let v : List (Fin n) := List.ofFn id
  refine ⟨v.map (fun i => [i]), ?_, ?_⟩
  · have he (l : List (Fin n)) : (l.map (fun i => [i])).flatten = l := by
      induction l with
      | nil => rfl
      | cons i l ih => simp [ih]
    rw [Partition, he]
  simp

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

theorem blocked_diagonal_le {m h : ℕ}
    (hB : (diagonal m : Raw ι K).Blocked (diagonal h)) : m ≤ h := by
  classical
  by_contra! hh
  obtain ⟨u, w, hu, hw, hgap⟩ := rank_gap hh
  obtain ⟨d, e, N, F, ht⟩ := hB u hu w 1
  obtain ⟨H, hH⟩ := output_bound (diagonal m : Raw ι K) (diagonal h) u e F
  obtain ⟨n, hn, hn', hsmall⟩ := hgap H N
  obtain ⟨s, hs, hb⟩ := seeds n
  obtain ⟨r, a, L, hr, ha, hL, herr⟩ := ht n hn s hs hb
  let p := Classical.arbitrary ι
  let X := Fin n → Fin m
  let v (x y : X) (i : ι) := if i = p then x else y
  let M := Matrix.of (fun x y : X => output a L (v x y))
  have hm : M.rank ≤ r*h^n := diagonal_power_rank p a (fun j i x z => (L j i x z : K))
  have hsize (σ : K →+* ℂ) (x y : X) : ‖σ (M x y)‖ ≤ 2^(H*n) :=
    hH a L hr ha hL σ (v x y)
  have he (x y : X) : Accurate w n ((1-M) x y) := by
    rw [Matrix.sub_apply, Matrix.one_apply, ← diagonal_power_entry p x y]
    exact herr (v x y)
  have hlarge := accurate_rank M (mul_pos hw hn') hm hsize he
  simp only [X, Fintype.card_fun, Fintype.card_fin] at hlarge
  exact (hsmall r hr).not_ge hlarge

end
end ZilberPink.Spectrum.Raw

/-!
## Nonzero supply and a uniform exact cost

Noncollapse of shared labels also excludes comparison of a
nonzero target with an identically zero supply.
-/

namespace ZilberPink.Spectrum.Raw
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
  [Field K] [NumberField K] {A B : Raw ι K}
open Tensor

theorem Blocked.nonzero (h : Blocked A B) (hA : ofRaw A ≠ 0) : ofRaw B ≠ 0 := by
  intro hB
  have hl : (diagonal 1 : Raw ι K).Restr A := by
    apply restricts.mp
    simpa [Tensor.diagonal] using bounded.one hA
  have hr : B.Restr (diagonal 0) := by
    apply restricts.mp
    rw [hB]
    exact bounded.zero _
  have hh := blocked_diagonal_le (((Blocked.of_restr hl).trans h).trans (Blocked.of_restr hr))
  omega

theorem Blocked.cost (h : Blocked A B) :
    ∃ R : ℕ, ofRaw A ≤ (R : Tensor ι K) * ofRaw B := by
  by_cases ha : ofRaw A = 0
  · exact ⟨1, by rw [ha]; exact bounded.zero _⟩
  obtain ⟨r, hr⟩ := bounded.bound (ofRaw A)
  exact ⟨r, by simpa only [mul_one] using bounded.mul₂ hr (bounded.one (h.nonzero ha))⟩

theorem blocked_diagonal_iff {m n : ℕ} : (diagonal m : Raw ι K).Blocked (diagonal n) ↔ m ≤ n := by
  refine ⟨blocked_diagonal_le, fun h => Blocked.of_restr (restricts.mp ?_)⟩
  rw [Tensor.diagonal, Tensor.diagonal]
  exact bounded.nat h

end
end ZilberPink.Spectrum.Raw
