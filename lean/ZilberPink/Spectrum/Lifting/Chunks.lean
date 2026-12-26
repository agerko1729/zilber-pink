import ZilberPink.Spectrum.Duality
import Mathlib.Analysis.Complex.Exponential

/-!
# Enlarging blocks and removing batches

For the order of choices in §A6 of OpenAI's *Adelic comparison
for tensors and Hodge filtrations*, the growth rate of entries
must be fixed before choosing the new block length. The bound
below depends only on the original alphabet.
-/

namespace ZilberPink.Spectrum.Raw
open scoped NumberField
noncomputable section
variable {ι : Type} {K : Type*} [Field K]

/-- Group whole blocks into chunks. All local maps remain integral
and the product agrees with the original map on every entry. -/
theorem coarse_maps [NumberField K] (D R : Raw ι K) (F : Finset (𝓞 K)) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ {n : ℕ} {s : List (List (Fin n))} {d : ℕ} {M : Maps D R n},
      Factors s d F M → ∀ k : ℕ, 0 < k → d ≤ k → k ≤ n →
        ∃ (P : Blocks n) (T : ∀ j, Maps D R (P.length j)), P.coarsens s ∧
          (∀ j, k ≤ P.length j ∧ P.length j ≤ 3*k) ∧ M = assemble P T ∧
          ∀ j i x y (σ : K →+* ℂ), ‖σ (T j i x y : K)‖ ≤ Real.exp (a * P.length j) := by
  obtain ⟨C, hC⟩ := Finite.exists_le (fun z : (K →+* ℂ) × ↥F => ‖z.1 (z.2.val : K)‖)
  let a := max 0 C
  have ha : 0 ≤ a := le_max_left _ _
  have hb : C ≤ Real.exp a := (le_max_right _ _).trans ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp a))
  refine ⟨a, ha, ?_⟩
  rintro n s d M ⟨Q, hQ, hd, L, hL, rfl⟩ k hk hdk hkn
  obtain ⟨P, hP, hp⟩ := Blocks.intervals hk hkn Q.seeds Q.seeds_partition
    (Q.seeds_size fun j => (hd j).trans hdk)
  obtain ⟨g, hg, hc⟩ := Q.nesting P hP
  let U (j : Fin P.q) (b : Q.children P j) : Maps D R (P.length j) :=
    fun i x y => L b i (fun t => x (g j b t)) (fun t => y (g j b t))
  let T (j : Fin P.q) : Maps D R (P.length j) := fun i x y => ∏ b, U j b i x y
  refine ⟨P, T, Q.coarsens_trans P hQ hP, hp, ?_, fun j i x y σ => ?_⟩
  · funext i x y
    simp only [assemble, T, U, hg]
    exact (Fintype.prod_fiberwise (Q.parent P)
      (fun b => L b i (fun t => x (Q.pos ⟨b, t⟩)) (fun t => y (Q.pos ⟨b, t⟩)))).symm
  let f := σ.comp (algebraMap (𝓞 K) K)
  change ‖f (∏ b, U j b i x y)‖ ≤ _
  rw [map_prod, norm_prod, mul_comm a, Real.exp_nat_mul]
  calc
    _ ≤ ∏ _ : Q.children P j, Real.exp a :=
      Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun b _ =>
        (hC (σ, ⟨U j b i x y, hL ..⟩)).trans hb
    _ ≤ _ := by
      rw [Finset.prod_const, Finset.card_univ]
      exact pow_le_pow_right₀ (Real.one_le_exp ha) (hc j)

variable [Fintype ι] [DecidableEq ι]

/-- A blocked comparison at one prescribed rate, precision and bound
on seed size. All the constants are fixed before the partition. -/
def BlockedAt (D Y : Raw ι K) (u : ℝ) (w b : ℕ) : Prop :=
  ∃ (d e N : ℕ) (F : Finset (𝓞 K)), ∀ n ≥ N, ∀ s : List (List (Fin n)),
    Partition s → (∀ t ∈ s, t.length ≤ b) →
      ∃ (r : ℕ) (a : Fin r → K) (L : Fin r → Maps D Y n), (r:ℝ) ≤ u^n ∧
        (∀ j, DyadicBound e n (a j)) ∧ (∀ j, Factors s d F (L j)) ∧
        ∀ x, Accurate w n ((D.power n).val x - output a L x)

theorem blocked_iff_at (D Y : Raw ι K) :
    Blocked D Y ↔ ∀ u : ℝ, 1 < u → ∀ w b : ℕ, BlockedAt D Y u w b := Iff.rfl

variable {D Y : Raw ι K} {n : ℕ}

private def oneMap (M : Maps D Y n) : Maps D ((diagonal 1).times Y) n :=
  fun i x y => M i x (fun t => (y t).2)

omit [DecidableEq ι] in
private theorem factors_oneMap {s : List (List (Fin n))} {d : ℕ} {F : Finset (𝓞 K)}
    {M : Maps D Y n} (hf : Factors s d F M) : Factors s d F (oneMap M) := by
  obtain ⟨P, hP, hd, L, hL, rfl⟩ := hf
  exact ⟨P, hP, hd, fun j => oneMap (L j), fun _ _ _ _ => hL .., rfl⟩

open private eval_labels from ZilberPink.Spectrum.Batches in
private theorem response_oneMap (M : Maps D Y n) (x : (D.power n).Index) :
    response (oneMap M) x = response M x := by
  unfold response
  rw [eval_labels]
  change (∑ _ : Fin n → Fin 1, response M x) = response M x
  simp

private theorem blockedAt_label {u : ℝ} {w b : ℕ} (h : BlockedAt D Y u w b) :
    BlockedAt D ((diagonal 1).times Y) u w b := by
  obtain ⟨d, e, N, F, hF⟩ := h
  refine ⟨d, e, N, F, fun n hn s hs hs' => ?_⟩
  obtain ⟨r, a, L, hr, ha, hL, herr⟩ := hF n hn s hs hs'
  refine ⟨r, a, fun j => oneMap (L j), hr, ha, fun j => factors_oneMap (hL j), ?_⟩
  simpa only [output, response_oneMap] using herr

/-- The batch length may depend on the rate and the precision. Once
selected it must work for arbitrarily large seed sizes. As in
`Raw.batched` in `Duality`, pad whole groups of seeds, fix the spare
outputs to the unit entry, and expand the spare inputs. -/
theorem unbatch [NumberField K] [Nonempty ι] (hD : ∃ x, D.val x = 1)
    (hY : ∀ x, ∃ a : 𝓞 K, Y.val x = (a:K))
    (h : ∀ u : ℝ, 1 < u → ∀ w : ℕ, ∃ j : ℕ, 0 < j ∧
      ∀ b : ℕ, BlockedAt (D.power j) (Y.power j) u (w*j) b) : Blocked D Y := by
  intro u hu w b
  let v := Real.sqrt (Real.sqrt u)
  have hv₁ : 1 < Real.sqrt u := by simpa using Real.sqrt_lt_sqrt zero_le_one hu
  have hv : 1 < v := by simpa [v] using Real.sqrt_lt_sqrt zero_le_one hv₁
  have he : v^4 = u := by
    rw [show 4=2*2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (zero_le_one.trans hu.le)]
  obtain ⟨j, hj, hcomp⟩ := h v hv w
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (((Fintype.card Y.Index:ℝ)+1)^j) hv
  let d := max (max j b) t
  have hjd : j ≤ d := (le_max_left j b).trans (le_max_left _ _)
  have hbd : b ≤ d := (le_max_right j b).trans (le_max_left _ _)
  have ht' := ht.le.trans (pow_le_pow_right₀ hv.le (show t ≤ d from le_max_right _ _))
  obtain ⟨l, hl⟩ := power_dyadic Y hY
  obtain ⟨d', e, N, F, hF⟩ := blockedAt_label (hcomp (3*d))
  refine ⟨d'*j, e+l, max d (N*j), F, fun n hn s hs hs' => ?_⟩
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
  obtain ⟨z, hz⟩ := hD
  let z' : (D.power k).Index := fun i _ => z i
  have hz' : (D.power k).val z' = 1 := by simp [Raw.power, z', hz]
  let I := Fin r × (Fin m → Fin 1) × (Y.power k).Index
  have hc : ((1:ℕ):ℝ) ≤ v^j := by simpa using one_le_pow₀ (n := j) hv.le
  have hcount : (Fintype.card I : ℝ) ≤ u^n := by
    rw [← he]
    exact batch_count v hv ht' hc hr hm hk hjd hq hkm
  refine blocked_test (fun t : I => a t.1 * (Y.power k).val t.2.2)
    (fun t => pullMaps E (L t.1) z' t.2.1 t.2.2) hcount (fun t => ?_)
    (fun t => hE _ _ _ _ hP (hL _) _ _ _) (batch_error E z' hz' a L w hkm herr)
  exact ((ha _).weaken (Nat.mul_le_mul_left e hm)).mul ((hl _ _).weaken (Nat.mul_le_mul_left l hk'))

end
end ZilberPink.Spectrum.Raw
