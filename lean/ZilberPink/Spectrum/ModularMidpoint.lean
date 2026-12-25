import ZilberPink.Spectrum.DirectSum
import ZilberPink.Spectrum.Denominators
import ZilberPink.Spectrum.Midpoint

/-!
# Contraction of a blocked restriction

Contract the extra leg separately in each block. Although the replacement
matrices can have denominators, only finitely many block sizes and input
matrices occur. Their replacements still have a finite alphabet.
-/

namespace ZilberPink.Spectrum.Raw
open scoped NumberField
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
variable {A B : Raw (Option ι) K} {n : ℕ}

private def legWeight {X : Type} (w : X → K) (a : Fin n → X) : K := ∏ t, w (a t)

omit [Fintype ι] [DecidableEq ι] in
private theorem contract_val (w : A.site none → K) (x : ((A.contract w).power n).Index) :
    ((A.contract w).power n).val x =
      ∑ a : Fin n → A.site none, legWeight w a * (A.power n).val (Option.rec a x) := by
  change (∏ t : Fin n, ∑ a, w a * A.val (Option.rec a (fun i => x i t))) = _
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.prod_mul_distrib]
  apply congrArg (legWeight w a * ·)
  refine Finset.prod_congr rfl fun t _ => congrArg A.val ?_
  funext i
  cases i <;> rfl

private theorem local_map (w : A.site none → K) (D : Raw ι K)
    (hD : ∀ l, ((B.power n).contract l).Restr (D.power n)) (L : Maps A B n) :
    ∃ M : KMaps (A.contract w) D n, ∀ x : ((A.contract w).power n).Index,
      ∑ a : Fin n → A.site none, legWeight w a * response L (Option.rec a x) =
        (D.power n).eval (fun i => M i (x i)) := by
  let T := { A.power n with val := response L }
  have h : T.Restr (B.power n) := ⟨fun i x y => (L i x y : K), fun _ => rfl⟩
  obtain ⟨l, hl⟩ := h.contract (legWeight w)
  exact hl.trans (hD l)

private theorem finite_maps (w : A.site none → K) (D : Raw ι K)
    (hD : ∀ n l, ((B.power n).contract l).Restr (D.power n))
    (d : ℕ) (F : Finset (𝓞 K)) :
    ∃ G : Finset K, ∀ n ≤ d, ∀ L : Maps A B n, (∀ i x y, L i x y ∈ F) →
      ∃ M : KMaps (A.contract w) D n, (∀ i x y, M i x y ∈ G) ∧
        ∀ x : ((A.contract w).power n).Index,
          ∑ a : Fin n → A.site none, legWeight w a * response L (Option.rec a x) =
            (D.power n).eval (fun i => M i (x i)) := by
  classical
  choose M hM using fun n (L : Maps A B n) => local_map w D (hD n) L
  let V (n : ℕ) := ∀ i, (A.power n).site i → (B.power n).site i → ↥F
  let X := Σ n : Fin (d+1), Σ _ : V n, Σ i, ((A.contract w).power n).site i × (D.power n).site i
  let f : X → K := fun ⟨n, q, i, x, y⟩ => M n (fun j a b => (q j a b).val) i x y
  refine ⟨Finset.univ.image f, fun n hn L hL => ⟨M n L, ?_, hM n L⟩⟩
  intro i x y
  let q : V n := fun j a b => ⟨L j a b, hL j a b⟩
  exact Finset.mem_image.mpr ⟨⟨⟨n, Nat.lt_succ_of_le hn⟩, q, i, x, y⟩, Finset.mem_univ _, rfl⟩

private theorem contract_assemble (w : A.site none → K) (P : Blocks n)
    (M : ∀ j, Maps A B (P.length j)) (x : ((A.contract w).power n).Index) :
    ∑ a : Fin n → A.site none, legWeight w a * response (assemble P M) (Option.rec a x) =
      ∏ j, ∑ b : Fin (P.length j) → A.site none, legWeight w b *
        response (M j) (Option.rec b (fun i t => x i (P.pos ⟨j, t⟩))) := by
  rw [Fintype.prod_sum, ← (P.words (A.site none)).sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hw : legWeight w a = ∏ j, legWeight w (P.words _ a j) := by
    unfold legWeight
    rw [← P.pos.prod_comp, Fintype.prod_sigma]
    rfl
  rw [hw, response_assemble, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  apply congrArg (fun y => legWeight w (P.words _ a j) * response (M j) y)
  funext i
  cases i <;> rfl

private theorem contract_factor (w : A.site none → K) (D : Raw ι K)
    (hD : ∀ n l, ((B.power n).contract l).Restr (D.power n))
    (d : ℕ) (F : Finset (𝓞 K)) :
    ∃ G : Finset K, ∀ {n s} (L : Maps A B n), Factors s d F L →
      ∃ (P : Blocks n) (Q : ∀ l, KMaps (A.contract w) D (P.length l)),
        P.coarsens s ∧ (∀ l, P.length l ≤ d) ∧ (∀ l i x y, Q l i x y ∈ G) ∧
        ∀ x : ((A.contract w).power n).Index,
          ∑ a : Fin n → A.site none, legWeight w a * response L (Option.rec a x) =
            blockResponse P Q x := by
  obtain ⟨G, hG⟩ := finite_maps w D hD d F
  refine ⟨G, fun L h => ?_⟩
  obtain ⟨P, hP, hp, M, hM, rfl⟩ := h
  choose Q hQ he using fun l => hG _ (hp l) (M l) (hM l)
  refine ⟨P, Q, hP, hp, hQ, fun x => ?_⟩
  rw [contract_assemble]
  exact Finset.prod_congr rfl fun l _ => he l (fun i t => x i (P.pos ⟨l, t⟩))

private theorem sum_output {r : ℕ} (c : Fin r → K) (L : Fin r → Maps A B n)
    (w : A.site none → K) (x : ((A.contract w).power n).Index) :
    ∑ a : Fin n → A.site none, legWeight w a * output c L (Option.rec a x) =
      ∑ j, c j * ∑ a : Fin n → A.site none, legWeight w a * response (L j) (Option.rec a x) := by
  simp only [output, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

open private exponential from ZilberPink.Spectrum.Accuracy

omit [Fintype ι] [DecidableEq ι] in
private theorem leg_bound [NumberField K] (w : A.site none → K)
    (hw : ∀ a, ∃ z : 𝓞 K, w a = (z : K)) :
    ∃ f : ℕ, ∀ n (a : Fin n → A.site none), DyadicBound f n (legWeight w a) := by
  let W : Raw Unit K := ⟨fun _ => A.site none, fun x => w (x ())⟩
  obtain ⟨f, hf⟩ := power_dyadic W (fun x => hw (x ()))
  exact ⟨f, fun n a => hf n (fun _ => a)⟩

private theorem contract_error {p g f r : ℕ} (c : Fin r → K) (L : Fin r → Maps A B n)
    (w : A.site none → K) (x : ((A.contract w).power n).Index)
    (hf : ∀ a : Fin n → A.site none, DyadicBound f n (legWeight w a))
    (hg : (Fintype.card (A.site none) : ℝ) ^ n ≤ 2 ^ (g * n))
    (ha : ∀ y, Accurate (p+g+f) n ((A.power n).val y - output c L y)) :
    Accurate p n (((A.contract w).power n).val x -
      ∑ j, c j * ∑ a : Fin n → A.site none, legWeight w a * response (L j) (Option.rec a x)) := by
  have hcard : (Fintype.card (Fin n → A.site none) : ℝ) ≤ 2 ^ (g * n) := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    exact hg
  have hm (a : Fin n → A.site none) :=
    Accurate.mul (w := p+g) (hf a) (ha (Option.rec a x))
  have hh := Accurate.sum (w := p) hcard hm
  simp only [mul_sub, Finset.sum_sub_distrib] at hh
  rw [contract_val w x, ← sum_output c L w x]
  exact hh

private theorem contract_integral [NumberField K] (h : A.Blocked B)
    (w : A.site none → K) (hw : ∀ a, ∃ z : 𝓞 K, w a = (z : K)) (D : Raw ι K)
    (hD : ∀ n l, ((B.power n).contract l).Restr (D.power n)) :
    (A.contract w).Relaxed D := by
  obtain ⟨f, hf⟩ := leg_bound w hw
  obtain ⟨g, hg⟩ := exponential (Fintype.card (A.site none))
  intro u hu p b
  obtain ⟨d, e, N, F, hdata⟩ := h u hu (p+g+f) b
  obtain ⟨G, hG⟩ := contract_factor w D hD d F
  refine ⟨d, e, N, G, fun n hn s hs hb => ?_⟩
  obtain ⟨r, c, L, hr, hc, hL, ha⟩ := hdata n hn s hs hb
  choose P Q hP hp hQ hv using fun j => hG (L j) (hL j)
  refine ⟨r, c, P, Q, hr, hc, hP, hp, hQ, fun x => ?_⟩
  simp only [← hv]
  exact contract_error c L w x (hf n) (hg n) ha

open private scale_restr from ZilberPink.Spectrum.DirectSum
open private clear_table from ZilberPink.Spectrum.IntegralMaps

/-- If every contraction of every power of B restricts from the corresponding
power of D, contracting A along any covector gives a blocked comparison with D. -/
theorem Blocked.contract_le [NumberField K] [Nonempty ι] (h : A.Blocked B)
    (w : A.site none → K) (D : Raw ι K)
    (hD : ∀ n (l : (B.power n).site none → K), ((B.power n).contract l).Restr (D.power n)) :
    (A.contract w).Blocked D := by
  obtain ⟨c, hc, hz⟩ := clear_table w
  let v := fun a => (c : K) * w a
  have hv a : ∃ z : 𝓞 K, v a = (z : K) := by
    obtain ⟨z, he⟩ := hz a
    exact ⟨z, he.symm⟩
  have hne : (c : K) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hr : (A.contract w).Restr (A.contract v) :=
    scale_restr (A.contract w) _ _ (c : K)⁻¹ (fun x => by
      simp [v, mul_assoc, ← Finset.mul_sum, hne])
  exact (Blocked.of_restr hr).trans (Blocked.of_relaxed (contract_integral h v hv D hD))

end
end ZilberPink.Spectrum.Raw

/-!
## Inserting a midpoint in the modular spectrum

The blocked comparison passes through one contraction if the
supply at every power admits the required restrictions. That
hypothesis follows for the paired polynomials used at a midpoint.
-/

namespace ZilberPink.Spectrum.Tensor
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
  [Field K] [NumberField K]
local notation "T" => Tensor ι K
local notation "U" => Tensor (Option ι) K

theorem descends_blocked : Descends (ι := ι) (K := K) blocked blocked := by
  rintro x y a b ⟨X, w, rfl, hx⟩ hy h
  obtain ⟨Y, rfl, _⟩ := integral_rep y
  obtain ⟨B, rfl, _⟩ := integral_rep b
  refine bounded_blocked.trans (blocked_of_le hx) (blocked_mk.mpr ?_)
  apply Raw.Blocked.contract_le (blocked_mk.mp h) w
  intro n l
  apply restricts.mp
  have hn := hy n
  rw [← power, ← power] at hn
  exact covers_mk.mp hn l

theorem modular_midpoint (f : T →+* ℝ) (hf : MonotoneMap blocked f) {p q : ι} (hp : p ≠ q) :
    ∃ g : U →+* ℝ, MonotoneMap blocked g ∧ (∀ x, g (pad x) = f x) ∧
      g (wire none (some p)) ^ 2 = f (wire p q) ∧
      g (wire none (some q)) ^ 2 = f (wire p q) :=
  descends_blocked.midpoint bounded_blocked f hf (fun _ _ h => hf _ _ (blocked_of_le h)) hp

theorem modular_interpolate (f : T →+* ℝ) (hf : MonotoneMap blocked f)
    {p q : ι} (h : p ≠ q) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ g : U →+* ℝ, MonotoneMap blocked g ∧ (∀ x, g (pad x) = f x) ∧
      (∀ a b, wireDist g (some a) (some b) = wireDist f a b) ∧
      wireDist g none (some p) = t * wireDist f p q ∧
      wireDist g none (some q) = (1-t) * wireDist f p q :=
  descends_blocked.interpolate bounded_blocked (fun _ _ h => blocked_of_le h) f hf
    (fun _ _ l => hf _ _ (blocked_of_le l)) h t ht ht'

end
end ZilberPink.Spectrum.Tensor
