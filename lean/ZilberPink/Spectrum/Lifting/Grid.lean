import ZilberPink.Spectrum.Lifting.Programs

/-!
# Products of contractions on the retained sites
-/

namespace ZilberPink.Spectrum.Lift
open scoped NumberField
noncomputable section
variable {ι τ κ : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
  [Fintype κ] [DecidableEq κ] [Field K]
  (φ : ι → τ) (D : Raw ι K) (R : Raw τ K) {n : ℕ} (P : Blocks n)

open private Raw.splitBlocks from ZilberPink.Spectrum.Blocked

def ground (M : Entry (Raw.merge φ D) R P → 𝓞 K) (v : (R.power n).Index → K)
    (x : (D.power n).Index) :=
  action (Raw.merge φ D) R P (fun j => (M j:K)) v (pad φ D x)

theorem ground_product (M : Entry (Raw.merge φ D) R P → 𝓞 K)
    (v : ∀ j, (R.power (P.length j)).Index → K) (x : (D.power n).Index) :
    ground φ D R P M (fun y => ∏ j, v j (fun i t => y i (P.pos ⟨j,t⟩))) x =
      ∏ j, applyBlock φ D R (P.length j) (fun i a b => M ⟨(j,i),a,b⟩) (v j)
        (fun i t => x i (P.pos ⟨j,t⟩)) := by
  let e := Raw.splitBlocks R P.length P.pos
  let f (j : Fin P.q) (i : τ) (y : (R.power (P.length j)).site i) : K :=
    M ⟨(j,i),split (Raw.merge φ D) P (pad φ D x) (j,i),y⟩
  change (∑ y, (∏ j, v j (e y j)) * ∏ a, _) = ∏ j, ∑ z, (∏ i, f j i (z i)) * v j z
  rw [Fintype.prod_sum, ← e.sum_comp]
  apply Finset.sum_congr rfl
  intro y _
  rw [Fintype.prod_prod_type, Finset.prod_mul_distrib, mul_comm]
  rfl

variable {t : ℕ} (B : Raw τ K) (ψ : Fin t → κ → τ) (A : Raw κ K)
  (e z : A.Index → K) (α : ℚ)

/-- The fixed global selection, independent of the partition used by a map. -/
def selected (n : ℕ) := Raw.gridSum B ψ A e z n (fun k => (t:ℚ)*α*n ≤ k)

theorem ground_selected (M : Entry (Raw.merge φ D) (Raw.grid B ψ A) P → 𝓞 K)
    (x : (D.power n).Index) :
    ground φ D (Raw.grid B ψ A) P M (selected B ψ A e z α n) x =
      ∑ v : ∀ j, Fin t → Fin (P.length j+1),
        if (t:ℚ)*α*n ≤ (∑ j, ∑ b, (v j b).val : ℕ) then
          ∏ j, applyBlock φ D (Raw.grid B ψ A) (P.length j) (fun i a b => M ⟨(j,i),a,b⟩)
            (Raw.gridType B ψ A e z (P.length j) (v j)) (fun i s => x i (P.pos ⟨j,s⟩)) else 0 := by
  simp only [ground, action, selected, Raw.gridSum_partition B ψ A e z P, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : (t:ℚ)*α*n ≤ (∑ j, ∑ b, (v j b).val : ℕ)
  · simp only [if_pos hv]
    exact ground_product φ D (Raw.grid B ψ A) P M
      (fun j => Raw.gridType B ψ A e z (P.length j) (v j)) x
  simp only [if_neg hv, zero_mul, Finset.sum_const_zero]

end
end ZilberPink.Spectrum.Lift

/-!
## Simulation for ground-field chunk maps in a finite alphabet
-/

namespace ZilberPink.Spectrum.Lift
open scoped NumberField
noncomputable section
variable {ι τ κ : Type} {K L : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
  [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
  [Field K] [NumberField K] [Field L] [Algebra K L]
  (φ : ι → τ) (D Y : Raw ι K) {t : ℕ} (B : Raw τ K) (ψ : Fin t → κ → τ)
  (A : Raw κ K) (e z : A.Index → K) (α : ℚ)

def cost {l : ℕ} (v : Fin t → Fin (l+1)) : ℚ := (∑ b, (v b).val : ℕ) - (t:ℚ)*α*l

def StrictGrid : Prop :=
  ∀ {σ : Type} (l : σ → ℕ), (∀ i, 0 < l i) →
  ∀ (M : ∀ i, Raw.Maps (Raw.merge φ D) (Raw.grid B ψ A) (l i))
    (v : ∀ i, Fin t → Fin (l i+1)) (s : Multiset σ), s ≠ 0 →
    0 ≤ (s.map (fun i => cost α (v i))).sum →
    ∀ f : Tensor ι K →+* ℝ, MonotoneMap (· ≤ ·) f →
      f (s.map (fun i => Tensor.ofRaw {D.power (l i) with
        val := applyBlock φ D (Raw.grid B ψ A) (l i) (M i) (Raw.gridType B ψ A e z (l i) (v i))})).prod <
      f (Tensor.ofRaw Y ^ (s.map l).sum)

private abbrev ListType (R : Raw τ K) (t h m : ℕ) :=
  Σ l : {k : Fin (h+1) // 0 < k.val}, (Fin t → Fin (l.val.val+1)) ×
    (∀ i, ((Raw.merge φ D).power l.val.val).site i → (R.power l.val.val).site i → Fin m)

variable (L)

/-- The same tables simulate every product of nonnegative total weight. -/
theorem ground_tables (hY : Tensor.ofRaw Y ≠ 0)
    (hs : StrictGrid φ D Y B ψ A e z α) (h : ℕ) (F : Finset (𝓞 K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C d : ℕ) (G : Finset (𝓞 K)), ∀ {n : ℕ} (P : Blocks n) (s : List (List (Fin n))),
      P.coarsens s → (∀ j, P.length j ≤ h) →
      ∀ (M : Entry (Raw.merge φ D) (Raw.grid B ψ A) P → 𝓞 K), (∀ i, M i ∈ F) →
      ∀ v : ∀ j, Fin t → Fin (P.length j+1), (t:ℚ)*α*n ≤ (∑ j, ∑ b, (v j b).val : ℕ) →
      Sim D Y s d G (C*Real.exp (ε*n)) 1 (fun x => algebraMap K L
        (∏ j, applyBlock φ D (Raw.grid B ψ A) (P.length j) (fun i a b => M ⟨(j,i),a,b⟩)
          (Raw.gridType B ψ A e z (P.length j) (v j)) (fun i u => x i (P.pos ⟨j,u⟩)))) := by
  classical
  let R := Raw.grid B ψ A
  let σ := ListType φ D R t h F.card
  let l (a : σ) := a.1.val.val
  let V (a : σ) : Fin t → Fin (l a + 1) := a.2.1
  let E : F ≃ Fin F.card := Fintype.equivFinOfCardEq (Fintype.card_coe F)
  let T (a : σ) : Raw.Maps (Raw.merge φ D) R (l a) := fun i x y => (E.symm (a.2.2 i x y)).val
  let O (a : σ) := applyBlock φ D R (l a) (T a) (Raw.gridType B ψ A e z (l a) (V a))
  have hl (a : σ) : 0 < l a := a.1.property
  obtain ⟨C,d,k,G,_,hk,hG⟩ := Raw.chunk_simulation D Y l (fun a => cost α (V a)) O hl hY (hs l hl T V) hε
  refine ⟨C,d,G,fun {n} P s hc hu M hM v hv => ?_⟩
  let u (j : Fin P.q) : σ :=
    ⟨⟨⟨P.length j, Nat.lt_succ_of_le (hu j)⟩, P.nonempty j⟩, v j,
      fun i a b => E ⟨M ⟨(j,i),a,b⟩, hM _⟩⟩
  have hw : 0 ≤ ∑ j, cost α (V (u j)) := by
    change 0 ≤ ∑ j, cost α (v j)
    simp only [cost, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum]
    rw [show ∑ j, P.length j = n from used_total P]
    exact sub_nonneg.mpr hv
  obtain ⟨r,b,H,_,hb,hH,hout⟩ := hG u P.pos hw
  refine ⟨b, fun _ => ((k:L)^r)⁻¹, H,hb,?_,hH s hc,fun x => ?_⟩
  · intro j f
    rw [map_inv₀, map_pow, map_natCast, norm_inv, norm_pow, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hk))
  have he (j : Fin P.q) : T (u j) = (fun i a b => M ⟨(j,i),a,b⟩) := by
    funext i a b
    exact congrArg Subtype.val (E.symm_apply_apply _)
  have ha := congrArg (algebraMap K L) (hout x)
  simp only [Raw.chunkVal, O, he, map_mul, map_inv₀, map_pow, map_natCast, map_sum,
    Finset.mul_sum] at ha
  exact ha

/-- Summing the tables over the accepted types recovers the action
on the global selection. The overhead counts types per block. -/
theorem ground_sim (hY : Tensor.ofRaw Y ≠ 0)
    (hs : StrictGrid φ D Y B ψ A e z α) (h : ℕ) (F : Finset (𝓞 K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C d : ℕ) (G : Finset (𝓞 K)), ∀ {n : ℕ} (P : Blocks n) (s : List (List (Fin n))),
      P.coarsens s → (∀ j, P.length j ≤ h) →
      ∀ (M : Entry (Raw.merge φ D) (Raw.grid B ψ A) P → 𝓞 K), (∀ i, M i ∈ F) →
      Sim D Y s d G ((((h:ℝ)+1)^t)^P.q * (C*Real.exp (ε*n))) 1
        (fun x => algebraMap K L (ground φ D (Raw.grid B ψ A) P M (selected B ψ A e z α n) x)) := by
  classical
  obtain ⟨C,d,G,hg⟩ := ground_tables L φ D Y B ψ A e z α hY hs h F hε
  refine ⟨C,d,G,fun {n} P s hc hu M hM => ?_⟩
  let V := ∀ j, Fin t → Fin (P.length j+1)
  let a (v : V) (x : (D.power n).Index) := algebraMap K L
    (if (t:ℚ)*α*n ≤ (∑ j, ∑ b, (v j b).val : ℕ) then
      ∏ j, applyBlock φ D (Raw.grid B ψ A) (P.length j) (fun i a b => M ⟨(j,i),a,b⟩)
        (Raw.gridType B ψ A e z (P.length j) (v j)) (fun i u => x i (P.pos ⟨j,u⟩)) else 0)
  have ha (v : V) : Sim D Y s d G (C * Real.exp (ε*n)) 1 (a v) := by
    dsimp only [a]
    split
    · exact hg P s hc hu M hM v ‹_›
    simp only [map_zero]
    exact Sim.zero (by positivity)
  have hv : (Fintype.card V:ℝ) ≤ (((h:ℝ)+1)^t)^P.q := by
    have hv' : Fintype.card V ≤ ((h+1)^t)^P.q := calc
      _ = ∏ j, (P.length j+1)^t := by simp [V, Fintype.card_pi]
      _ ≤ ∏ _ : Fin P.q, (h+1)^t := Finset.prod_le_prod' fun j _ => Nat.pow_le_pow_left (Nat.succ_le_succ (hu j)) _
      _ = _ := by simp
    exact_mod_cast hv'
  simp only [ground_selected, map_sum]
  exact (Sim.sum a ha).mono le_rfl (by rfl) (mul_le_mul_of_nonneg_right hv (by positivity)) le_rfl

end
end ZilberPink.Spectrum.Lift

/-!
## Relative basis expansion of a lifted contraction

In §A6 of OpenAI's *Adelic comparison for tensors and Hodge
filtrations*, each block and each full leg contributes one basis
index. The coefficient of each term belongs to the extension
field. The map entries belong to a fixed finite subset of
the ring of integers of the ground field.
-/

namespace ZilberPink.Spectrum.Lift
open scoped NumberField
noncomputable section
variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
local notation "I" => Fin (Module.finrank K L)

open private Raw.clear_table from ZilberPink.Spectrum.IntegralMaps in
/-- Clearing denominators of the coordinates only decreases the
conjugate bounds on the rescaled basis vectors. -/
private theorem integral_coordinates :
    ∃ q : ℝ, 0 ≤ q ∧ ∀ F : Finset (𝓞 L), ∃ (B : I → L) (c : ↥F → I → 𝓞 K),
      (∀ i (σ : L →+* ℂ), ‖σ (B i)‖ ≤ Real.exp q) ∧
      ∀ x : F, (x.val:L) = ∑ i, B i * algebraMap K L (c x i:K) := by
  classical
  let B := Module.finBasis K L
  obtain ⟨C, hC⟩ := Finite.exists_le (fun z : I × (L →+* ℂ) => ‖z.2 (B z.1)‖)
  let q := max 0 C
  have hb : C ≤ Real.exp q := (le_max_right _ _).trans ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp q))
  refine ⟨q, le_max_left _ _, fun F => ?_⟩
  obtain ⟨d, hd, hu⟩ := Raw.clear_table (fun z : ↥F × I => B.repr (z.1.val:L) z.2)
  choose c hc using hu
  refine ⟨fun i => B i / (d:L), fun x i => c (x,i), ?_, fun x => ?_⟩
  · intro i σ
    rw [map_div₀, map_natCast, norm_div, Complex.norm_natCast]
    exact (div_le_self (norm_nonneg _) (by exact_mod_cast (show 1 ≤ d from hd))).trans ((hC (i,σ)).trans hb)
  refine (B.sum_repr (x.val:L)).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [Algebra.smul_def, hc, map_mul, map_natCast, ← mul_assoc, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne')]
  exact mul_comm _ _

variable {K} {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
  (φ : ι → τ) (D : Raw ι K) (R : Raw τ K)

/-- There is one basis choice per block and full leg, shared by all
entries of the corresponding matrix. Its scalar stays outside the
contraction. The same expansion works for every input and output. -/
theorem on_relative_basis :
    let m := (Module.finrank K L)^(Fintype.card τ)
    ∃ b : ℝ, 0 ≤ b ∧
      ∀ F : Finset (𝓞 L), ∃ G : Finset (𝓞 K), ∀ {n : ℕ} (P : Blocks n)
        (T : Entry (Raw.merge φ D) R P → 𝓞 L), (∀ j, T j ∈ F) →
        ∃ (a : Fin (m^P.q) → L) (g : Fin (m^P.q) → Entry (Raw.merge φ D) R P → 𝓞 K),
          (∀ i (σ : L →+* ℂ), ‖σ (a i)‖ ≤ Real.exp (b*n)) ∧ (∀ i j, g i j ∈ G) ∧
          ∀ v x, on φ D R P T v x = ∑ i, a i * algebraMap K L
            (action (Raw.merge φ D) R P (fun j => (g i j:K)) v (pad φ D x)) := by
  classical
  intro m
  obtain ⟨q, hq, hB⟩ := integral_coordinates K L
  refine ⟨q*Fintype.card τ, by positivity, fun F => ?_⟩
  obtain ⟨B, c, hb, hc⟩ := hB F
  let G := Finset.univ.image (fun x : ↥F × I => c x.1 x.2)
  refine ⟨G, fun {n} P T hT => ?_⟩
  let X := Coord (ι := τ) P → I
  let e : Fin (m^P.q) ≃ X := Fintype.equivOfCardEq (by
    simp only [m, X, Coord, Fintype.card_fin, Fintype.card_fun, Fintype.card_prod, ← pow_mul]
    rw [Nat.mul_comm])
  let a (f : X) := ∏ j, B (f j)
  let g (f : X) (j : Entry (Raw.merge φ D) R P) := c ⟨T j, hT j⟩ (f j.1)
  refine ⟨a ∘ e, g ∘ e, ?_, ?_, fun v x => ?_⟩
  · intro i σ
    change ‖σ (∏ j, B (e i j))‖ ≤ _
    rw [map_prod, norm_prod]
    refine (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hb (e i j) σ)).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      ← Real.exp_nat_mul, Nat.cast_mul, Real.exp_le_exp]
    have hn : (P.q:ℝ) ≤ n := Nat.cast_le.mpr P.count_le
    linarith only [mul_le_mul_of_nonneg_left hn (mul_nonneg hq (Nat.cast_nonneg (Fintype.card τ)))]
  · intro i j
    exact Finset.mem_image_of_mem _ (Finset.mem_univ ((⟨T j, hT j⟩:↥F), e i j.1))
  let u := address (Raw.merge φ D) R P (pad φ D x)
  have hprod (y : (R.power n).Index) :
      (∏ j, (T (u y j) : L)) = ∑ f : X, a f * algebraMap K L (∏ j, (g f (u y j) : K)) := by
    have ht (j : Coord (ι := τ) P) : (T (u y j):L) =
        ∑ i, B i * algebraMap K L (c ⟨T (u y j), hT _⟩ i : K) := hc ⟨T (u y j), hT _⟩
    simp only [ht, Fintype.prod_sum, Finset.prod_mul_distrib, map_prod]
    rfl
  trans ∑ f : X, a f * algebraMap K L
    (action (Raw.merge φ D) R P (fun j => (g f j:K)) v (pad φ D x))
  · change (∑ y, algebraMap K L (v y) * ∏ j, (T (u y j):L)) =
      ∑ f : X, a f * algebraMap K L (∑ y, v y * ∏ j, (g f (u y j):K))
    simp only [hprod, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  exact (e.sum_comp _).symm

/-- The exponential rates can be fixed before the choice of alphabet. -/
theorem basis_expansion :
    ∃ m : ℕ, 0 < m ∧ ∃ b : ℝ,
      ∀ F : Finset (𝓞 L), ∃ G : Finset (𝓞 K), ∀ {n : ℕ} (P : Blocks n)
        (T : Entry (Raw.merge φ D) R P → 𝓞 L), (∀ j, T j ∈ F) →
        ∃ (a : Fin (m^P.q) → L) (g : Fin (m^P.q) → Entry (Raw.merge φ D) R P → 𝓞 K),
          (∀ i (σ : L →+* ℂ), ‖σ (a i)‖ ≤ Real.exp (b*n)) ∧ (∀ i j, g i j ∈ G) ∧
          ∀ v x, on φ D R P T v x = ∑ i, a i * algebraMap K L
            (action (Raw.merge φ D) R P (fun j => (g i j:K)) v (pad φ D x)) := by
  obtain ⟨b, _, hb⟩ := on_relative_basis L φ D R
  exact ⟨_, pow_pos Module.finrank_pos _, b, hb⟩

end
end ZilberPink.Spectrum.Lift

/-!
## Uniform simulation of the selected grid terms

In §A6 of OpenAI's *Adelic comparison for tensors and Hodge
filtrations*, the extension field is chosen before the chunk
length. This makes the number of relative basis choices and
the number of count patterns per chunk affordable at any
positive exponential rate. We also reserve a factor of four
per chunk for the signed expansion.
-/

namespace ZilberPink.Spectrum.Lift
open scoped NumberField
noncomputable section

private theorem chunk_rate (m t k₀ : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k ≥ k₀, ∀ {n : ℕ} (P : Blocks n), (∀ j, k ≤ P.length j) →
      (4:ℝ)^P.q * (m:ℝ)^P.q * ((((3*k:ℕ):ℝ)+1)^t)^P.q ≤ Real.exp (δ*n) := by
  let v := Real.exp (δ/((t:ℝ)+1))
  have hv : 1 < v := Real.one_lt_exp_iff.mpr (by positivity)
  obtain ⟨k, _, hk, hb⟩ := pattern_length v hv (max k₀ (4*m))
  refine ⟨k, (le_max_left _ _).trans hk, fun {n} P hl => ?_⟩
  have hm : (4:ℝ)*m ≤ k := by exact_mod_cast (le_max_right k₀ (4*m)).trans hk
  have hq : P.q*k ≤ n := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun j _ => hl j
    rw [show ∑ j, P.length j = n from used_total P] at h
    simpa using h
  have ht : (4:ℝ)*m*(3*k+1)^t ≤ Real.exp (δ*k) := calc
    _ ≤ v^k*(v^k)^t := mul_le_mul (by linarith only [hm, hb, Nat.cast_nonneg (α := ℝ) k])
      (pow_le_pow_left₀ (by positivity) hb _) (by positivity) (by positivity)
    _ = _ := by
      rw [← pow_succ', ← pow_mul]
      unfold v
      rw [← Real.exp_nat_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      congr 1
      field_simp
  rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_pow, ← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) ht _).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp, mul_left_comm, ← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hq) hδ.le

variable {ι τ κ : Type} {K : Type*} (L : Type*) [Fintype ι] [DecidableEq ι] [Nontrivial ι]
  [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
  [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (φ : ι → τ) (D Y : Raw ι K) {t : ℕ} (B : Raw τ K) (ψ : Fin t → κ → τ)
  (A : Raw κ K) {Ω : Type*} [Finite Ω] (e z : Ω → A.Index → K) (α : ℚ)

/-- One chunk length works for every alphabet of lifted entries.
For each alphabet the threshold, size bound and output alphabet
then work simultaneously for all selected inputs and seed partitions. -/
theorem grid_high (hY : Tensor.ofRaw Y ≠ 0)
    (hs : ∀ i, StrictGrid φ D Y B ψ A (e i) (z i) α) :
    High L φ D Y (Raw.grid B ψ A) (fun i => selected B ψ A (e i) (z i) α) := by
  classical
  letI := Fintype.ofFinite Ω
  let R := Raw.grid B ψ A
  obtain ⟨m, _, b, hb⟩ := basis_expansion L φ D R
  intro ε hε k₀
  let δ := ε/3
  have hδ : 0 < δ := by positivity
  obtain ⟨k, hk, hrate⟩ := chunk_rate m t k₀ hδ
  refine ⟨k, hk, fun F => ?_⟩
  obtain ⟨F', hF'⟩ := hb F
  choose C d G hG using fun i => ground_sim L φ D Y B ψ A (e i) (z i) α hY (hs i) (3*k) F' hδ
  have hexp : 1 < Real.exp δ := Real.one_lt_exp_iff.mpr hδ
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((Finset.univ.sup C : ℕ):ℝ) hexp
  refine ⟨b, Finset.univ.sup d, N, Finset.univ.biUnion G, fun n hn s P hP hl i T hT => ?_⟩
  obtain ⟨a, g, ha, hg, he⟩ := hF' P T hT
  let v := selected B ψ A (e i) (z i) α n
  let H (r : Fin (m^P.q)) (x : (D.power n).Index) :=
    a r * algebraMap K L (ground φ D R P (g r) v x)
  let u := ((((3*k:ℕ):ℝ)+1)^t)^P.q
  have hsim (r : Fin (m^P.q)) : Sim D Y s (d i) (G i)
      (u * (C i*Real.exp (δ*n))) (Real.exp (b*n)) (H r) := by
    have h := (hG i P s hP (fun j => (hl j).2) (g r) (hg r)).scale (ha r)
    rwa [mul_one] at h
  have hC : (C i:ℝ) ≤ Real.exp (δ*n) := by
    rw [mul_comm δ, Real.exp_nat_mul]
    exact (Nat.cast_le.mpr (Finset.le_sup (f := C) (Finset.mem_univ i))).trans
      (hN.le.trans (pow_le_pow_right₀ hexp.le hn))
  have hcount : (Fintype.card (Fin (m^P.q)):ℝ) * (u * (C i*Real.exp (δ*n))) ≤
      Real.exp (ε*n) / 4^P.q := by
    rw [le_div_iff₀ (by positivity), Fintype.card_fin, Nat.cast_pow]
    calc
      _ = ((4:ℝ)^P.q * (m:ℝ)^P.q * u) * (C i * Real.exp (δ*n)) := by ring
      _ ≤ Real.exp (δ*n) * (Real.exp (δ*n) * Real.exp (δ*n)) :=
        mul_le_mul (hrate P (fun j => (hl j).1)) (mul_le_mul_of_nonneg_right hC (by positivity))
          (by positivity) (by positivity)
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; unfold δ; congr 1; ring
  change Sim D Y _ _ _ _ _ (on φ D R P T v)
  rw [show on φ D R P T v = (fun x => ∑ r, H r x) from funext (he v)]
  exact (Sim.sum H hsim).mono (Finset.le_sup (f := d) (Finset.mem_univ i))
    (fun _ hx => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩) hcount le_rfl

end
end ZilberPink.Spectrum.Lift
