import ZilberPink.Spectrum.Lifting.Programs
import ZilberPink.Spectrum.Lifting.Trace
import ZilberPink.Spectrum.Lifting.Chunks

/-!
# Lifting a single blocked term

At the distinguished embeddings the comparison uses the full input
tensor. At the other embeddings it uses the small residuals, one
per infinite place downstairs. The same integral entries work at
every place and every output.
-/

namespace ZilberPink.Spectrum.Lift
open TraceCover NumberField Module
open scoped NumberField
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {B δ : ℝ}

/-- The alphabet is uniform in the power length, formats, partitions and term. -/
def alphabet (p : Rounding K L B δ) (m : ℕ) (c : ℝ) : Finset (𝓞 L) :=
  (p.finite m (Real.exp (c*m))).choose

private theorem scalar_bound [IsTotallyComplex K] (p : Rounding K L B δ) {n : ℕ} (hn : 0 < n)
    (hp : p.start ≤ n) (hB : 0 ≤ B) (hδ : δ ≤ 1) {c : ℝ} (hc : 0 ≤ c) {α : K}
    (ha : ∀ w : InfinitePlace K, ‖w.embedding α‖ ≤ Real.exp (c*n))
    (j : Outcome L) (σ : L →+* ℂ) :
    ‖σ (p.draw n α j:L)‖ ≤ Real.exp ((1+c)*n) := by
  obtain ⟨⟨w,i⟩,hi⟩ := (index K L).surjective (InfinitePlace.mk σ)
  change InfinitePlace.mk σ (p.draw n α j:L) ≤ _
  rw [← hi,← mk_lift,InfinitePlace.apply]
  by_cases h : i = first K L
  · subst i
    have he := (p.approx n hp α w j).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right ((neg_nonpos.mpr hB).trans hc) (Nat.cast_nonneg n)))
    refine (norm_le_norm_sub_add _ _).trans ((add_le_add he (ha w)).trans ?_)
    rw [← two_mul,add_mul,one_mul,Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by
      linarith only [Real.add_one_le_exp (n:ℝ),show (1:ℝ) ≤ n from Nat.one_le_cast.mpr hn])
        (Real.exp_nonneg _)
  exact (p.other n hp α w i h j).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (hδ.trans (le_add_of_nonneg_right hc)) (Nat.cast_nonneg n)))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (D R : Raw ι K) (P : Blocks n)

private theorem length_le (i : Fin P.q) : P.length i ≤ n := by
  exact (Finset.single_le_sum (f := P.length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq (used_total P)

omit [NumberField K] in
private theorem site_le (y : (R.power n).Index) (hn : 0 < n) (i : ι) :
    Fintype.card (R.site i) ≤ Fintype.card R.Index := by
  let x : R.Index := fun j => y j ⟨0,hn⟩
  exact Fintype.card_le_of_surjective (fun w : R.Index => w i)
    (fun a => ⟨Function.update x i a,Function.update_self _ _ _⟩)

/-- A single draw for all output entries. Only the cardinality of the
whole input format is needed, even when a site is empty. -/
theorem term_lift [IsTotallyComplex K] (p : Rounding K L B δ) (orig : Entry D R P → K)
    (α : K) (v : InfinitePlace K → (R.power n).Index → ℂ) {m : ℕ} {θ c H W : ℝ}
    (hn : 0 < n) (hc : 0 ≤ c) (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hθ : θ ≤ 1)
    (hsmall : (3*c*θ+2*δ)*Fintype.card ι ≤ 1)
    (hlarge : 5+3*c+(2+c)*Fintype.card ι+H ≤ B*θ)
    (hl : ∀ j, p.start ≤ P.length j) (hu : ∀ j, P.length j ≤ m)
    (hK : ((Fintype.card (InfinitePlace K)*finrank K L:ℕ):ℝ) ≤ Real.exp n)
    (hD : (Fintype.card D.Index:ℝ) ≤ Real.exp W)
    (hR : (Fintype.card R.Index:ℝ) ≤ Real.exp c)
    (hG : ∀ (w : InfinitePlace K) i, ‖w.embedding (orig i)‖ ≤ Real.exp (c*P.length i.1.1))
    (hα : ∀ w : InfinitePlace K, ‖w.embedding α‖ ≤ Real.exp (c*n))
    (hfull : ∀ (w : InfinitePlace K) y, ‖w.embedding ((R.power n).val y)‖ ≤ Real.exp (c*n))
    (he : ∀ w, ∑ y, ‖v w y‖^2 ≤ Real.exp (-(2*H+W+3)*n)) :
    ∃ (t : 𝓞 L) (f : Entry D R P → 𝓞 L),
      (∀ σ : L →+* ℂ, ‖σ (t:L)‖ ≤ Real.exp ((1+c)*n)) ∧ (∀ i, f i ∈ alphabet p m c) ∧
      (∀ (w : InfinitePlace K) x,
        ‖w.embedding (α * action D R P orig (R.power n).val x) -
          lift L w (first K L) (t:L) * expansion D R P θ (w.embedding ∘ orig)
            (fun j => lift L w (first K L) (f j:L)) (w.embedding ∘ (R.power n).val) x‖ ≤ Real.exp (-H*n)) ∧
      ∀ w i, i ≠ first K L → ∀ x,
        ‖lift L w i (t:L) * expansion D R P θ (w.embedding ∘ orig)
          (fun j => lift L w i (f j:L)) (v w) x‖ ≤ Real.exp ((3-H)*n) := by
  classical
  have hp : p.start ≤ n := by
    let j := (P.pos.symm ⟨0,hn⟩).1
    exact (hl j).trans (length_le P j)
  obtain ⟨ξ,hξ⟩ : ∃ ξ : Entry D R P → Outcome L, ∀ w i, i ≠ first K L →
      ∀ U, (used P U:ℝ) ≤ θ*n → ∀ x, ‖action D R P (hybrid D R P (w.embedding ∘ orig)
        (fun j => lift L w i (sample D R P p orig ξ j:L)) U) (v w) x‖ ≤ Real.exp (-H*n) := by
    rcases isEmpty_or_nonempty (R.power n).Index with h | ⟨⟨y⟩⟩
    · letI := h
      refine ⟨fun _ => 0,fun _ _ _ _ _ _ => ?_⟩
      simp [action,Real.exp_nonneg]
    refine simultaneous D R P p orig (a := c) (c := c) hδ (by positivity) ?_ hl hK hD
      (fun i => (Nat.cast_le.mpr (site_le R y hn i)).trans hR) hG v he
    rw [show c+2*c = 3*c by ring]
    exact hsmall
  let t := p.draw n α 0
  let f := sample D R P p orig ξ
  refine ⟨t,f,scalar_bound p hn hp hB hδ' hc hα 0,fun i => ?_,fun w x => ?_,fun w i hi x => ?_⟩
  · refine (p.finite m (Real.exp (c*m))).choose_spec _ (hu _) _ (fun w => ?_) _
    rw [← w.norm_embedding_eq]
    exact (hG w i).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hu _)) hc))
  · rw [map_mul,act_map]
    have hu' i : ‖w.embedding (orig i) - lift L w (first K L) (f i:L)‖ ≤ Real.exp (-B*P.length i.1.1) := by
      rw [norm_sub_rev]
      exact p.approx _ (hl _) _ w (ξ i)
    have ht : ‖w.embedding α - lift L w (first K L) (t:L)‖ ≤ Real.exp (-B*n) := by
      rw [norm_sub_rev]
      exact p.approx n hp α w 0
    refine (expansion_error D R P θ _ _ _ x hn hc hB hθ (hG w) hu' (hα w) ht (hfull w) hR).trans ?_
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hlarge]) (Nat.cast_nonneg _))
  refine (expansion_bound D R P θ _ _ _ x (p.other n hp α w i hi 0) (fun U hh => hξ w i hi U hh x)).trans ?_
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hδ']) (Nat.cast_nonneg _))

end
end ZilberPink.Spectrum.Lift

/-!
## Simulating a term in the lifted trace

The selected parts of the input can differ from place to place.
They pass through a single integral linear form at each output.
-/

namespace ZilberPink.Spectrum.Lift
open NumberField TraceCover Module
open scoped NumberField
noncomputable section
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
    {K L : Type*} [Field K] [Field L] [Algebra K L] (φ : ι → τ)
    (D Y : Raw ι K) (R : Raw τ K) {n : ℕ} (P : Blocks n)
local notation "X" => Raw.merge φ D

private def signedOn (θ : ℝ) (a : 𝓞 L) (orig lifted : Entry X R P → 𝓞 L)
    (v : (R.power n).Index → K) (x : (D.power n).Index) : L :=
  (a:L) * expansion X R P θ (fun j => (orig j:L)) (fun j => (lifted j:L))
    (fun j => algebraMap K L (v j)) (pad φ D x)

private theorem signed_sim (θ : ℝ) (a : 𝓞 L) (orig lifted : Entry X R P → 𝓞 L)
    (v : (R.power n).Index → K) {s : List (List (Fin n))} {d : ℕ}
    {F : Finset (𝓞 K)} {G : Finset (𝓞 L)} {r b C : ℝ}
    (ha : ∀ σ : L →+* ℂ, ‖σ (a:L)‖ ≤ C) (ho : ∀ i, orig i ∈ G) (hl : ∀ i, lifted i ∈ G)
    (hs : ∀ T, (∀ i, T i ∈ G) → Sim D Y s d F r b (on φ D R P T v)) :
    Sim D Y s d F (4^P.q*r) (C*b) (signedOn φ D R P θ a orig lifted v) := by
  let z (t : Terms P θ) x := (t.sign:L) * on φ D R P (hybrid X R P orig lifted t.V) v x
  have hsim (t : Terms P θ) : Sim D Y s d F r b (z t) := by
    have h := hs (hybrid X R P orig lifted t.V) (fun i => by
      unfold hybrid
      split
      · exact ho i
      exact hl i)
    have ht : ∀ σ : L →+* ℂ, ‖σ (t.sign:L)‖ ≤ 1 := by
      intro σ
      rw [map_intCast,t.norm_sign]
    simpa only [one_mul] using h.scale ht
  obtain ⟨t,_,_,ht,_⟩ := hs orig ho
  have hr : 0 ≤ r := (Nat.cast_nonneg t).trans ht
  have hc : (Fintype.card (Terms P θ):ℝ) ≤ 4^P.q := by exact_mod_cast Terms.card_le P θ
  have he : signedOn φ D R P θ a orig lifted v = fun x => (a:L) * ∑ t, z t x := by
    funext x
    unfold signedOn expansion
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    have hh : (fun j => (↑(hybrid X R P orig lifted t.V j):L)) =
        hybrid X R P (fun j => (orig j:L)) (fun j => (lifted j:L)) t.V := by
      funext j
      exact apply_ite (algebraMap (𝓞 L) L) _ _ _
    simp only [z,on,hh]
  rw [he]
  exact ((Sim.sum z hsim).scale ha).mono le_rfl (Finset.Subset.refl _) (mul_le_mul_of_nonneg_right hc hr) le_rfl

variable [NumberField K] [NumberField L]

/-- The bounds at all complex embeddings cut out a finite set of integers. -/
theorem arch_alphabet (K : Type*) [Field K] [NumberField K] (m : ℕ) (c : ℝ) :
    ∃ F : Finset (𝓞 K), ∀ x : 𝓞 K, (∀ σ : K →+* ℂ, ‖σ (x:K)‖ ≤ Real.exp (c*m)) → x ∈ F := by
  have h := (Embeddings.finite_of_norm_le K ℂ (Real.exp (c*m))).preimage RingOfIntegers.coe_injective.injOn
  exact ⟨h.toFinset,fun x hx => h.mem_toFinset.mpr ⟨x.property,hx⟩⟩

private theorem signed_map (θ : ℝ) (a : 𝓞 L) (orig : Entry X R P → 𝓞 K)
    (lifted : Entry X R P → 𝓞 L) (v : (R.power n).Index → K) (x : (D.power n).Index)
    (w : InfinitePlace K) (i : Fin (finrank K L)) :
    lift L w i (signedOn φ D R P θ a (algebraMap (𝓞 K) (𝓞 L) ∘ orig) lifted v x) =
      lift L w i (a:L) * expansion X R P θ (fun j => w.embedding (orig j:K))
        (fun j => lift L w i (lifted j:L)) (w.embedding ∘ v) (pad φ D x) := by
  have he (z : 𝓞 K) : (algebraMap (𝓞 K) (𝓞 L) z : L) = algebraMap K L (z:K) := rfl
  simp only [signedOn,map_mul,expansion_map,Function.comp_def,he,lift_algebraMap]

/-- The alphabet may be any common enlargement of the rounding alphabet
and the original integral entries, mapped into the extension. -/
theorem simulate_term [IsTotallyComplex K] {B δ : ℝ} (p : Rounding K L B δ)
    (M : ∀ j, Raw.Maps X R (P.length j)) (α : K) {S : Finset (FinitePlace K)}
    (V : InfinitePlace K ⊕ ↥S → (R.power n).Index → K) {m : ℕ} {θ c H W : ℝ}
    (hn : 0 < n) (hc : 0 ≤ c) (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hθ : θ ≤ 1)
    (hsmall : (3*c*θ+2*δ)*Fintype.card τ ≤ 1)
    (hlarge : 5+3*c+(2+c)*Fintype.card τ+H ≤ B*θ)
    (hl : ∀ j, p.start ≤ P.length j) (hu : ∀ j, P.length j ≤ m)
    (hK : ((Fintype.card (InfinitePlace K)*finrank K L:ℕ):ℝ) ≤ Real.exp n)
    (hD : (Fintype.card D.Index:ℝ) ≤ Real.exp W)
    (hR : (Fintype.card R.Index:ℝ) ≤ Real.exp c)
    (hM : ∀ (w : InfinitePlace K) i, ‖w.embedding (entries X R P M i:K)‖ ≤ Real.exp (c*P.length i.1.1))
    (hα : ∀ w : InfinitePlace K, ‖w.embedding α‖ ≤ Real.exp (c*n))
    (hfull : ∀ (w : InfinitePlace K) y, ‖w.embedding ((R.power n).val y)‖ ≤ Real.exp (c*n))
    (he : ∀ w : InfinitePlace K, ∑ y, ‖w.embedding ((R.power n).val y - V (.inl w) y)‖^2 ≤ Real.exp (-(2*H+W+3)*n))
    {s : List (List (Fin n))} {d : ℕ} {F : Finset (𝓞 K)} {G : Finset (𝓞 L)} {r b : ℝ}
    (hf : alphabet p m c ⊆ G) (hg : ∀ i, algebraMap (𝓞 K) (𝓞 L) (entries X R P M i) ∈ G)
    (hs : ∀ w T, (∀ i, T i ∈ G) → Sim D Y s d F r b (on φ D R P T (V w))) :
    ∃ Q : ((R.power n).Index → K) → (D.power n).Index → L,
      (∀ x, IntegralForm (fun z => Q z x)) ∧
      (∀ (w : InfinitePlace K) x, ‖lift L w (first K L) (Q (R.power n).val x) -
        w.embedding (α * Raw.response (Raw.assemble P M) (pad φ D x))‖ ≤ Real.exp (-H*n)) ∧
      (∀ w i, i ≠ first K L → ∀ x, ‖lift L w i (Q (R.power n).val x - Q (V (.inl w)) x)‖ ≤
        Real.exp ((3-H)*n)) ∧
      ∀ w, Sim D Y s d F (4^P.q*r) (Real.exp ((1+c)*n)*b) (Q (V w)) := by
  let g := entries X R P M
  let v (w : InfinitePlace K) := w.embedding ∘ ((R.power n).val - V (.inl w))
  obtain ⟨t,f,ht,hf',hfirst,hother⟩ := term_lift X R P p (fun j => (g j:K)) α v
    hn hc hB hδ hδ' hθ hsmall hlarge hl hu hK (by rw [pad_card]; exact hD) hR hM hα hfull he
  let o := algebraMap (𝓞 K) (𝓞 L) ∘ g
  let Q := signedOn φ D R P θ t o f
  have hq (x) : IntegralForm (fun z => Q z x) := expansion_integral X R P θ o f t (pad φ D x)
  refine ⟨Q,hq,fun w x => ?_,fun w i hi x => ?_,fun w => ?_⟩
  · rw [norm_sub_rev,← action_eq]
    unfold Q o
    rw [signed_map]
    exact hfirst w (pad φ D x)
  · rw [(hq x).sub]
    unfold Q o
    rw [signed_map]
    exact hother w i hi (pad φ D x)
  exact signed_sim φ D Y R P θ t o f (V w) ht hg (fun i => hf (hf' i)) (hs w)

end
end ZilberPink.Spectrum.Lift

/-!
## Uniform choice of the field and the block program

The original alphabet supplies a growth rate independently of the
coarsening. This fixes the required relative degree. Only then do
we choose the block lengths and a finite alphabet upstairs.
-/

namespace ZilberPink.Spectrum.Lift
open NumberField TraceCover Module
open scoped NumberField
noncomputable section
universe u

private theorem parameters {c a : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (H : ℝ) :
    ∃ θ B : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 0 ≤ B ∧ (3*c*θ+2*θ)*a ≤ 1 ∧ 5+3*c+(2+c)*a+H ≤ B*θ := by
  let d := (3*c+2)*a+1
  have hd : 1 ≤ d := le_add_of_nonneg_left (by positivity)
  have hd' : 0 < d := zero_lt_one.trans_le hd
  refine ⟨d⁻¹,(5+3*c+(2+c)*a+max H 0)*d,inv_pos.mpr hd',inv_le_one_of_one_le₀ hd,by positivity,?_,?_⟩
  · rw [← add_mul,mul_right_comm,← div_eq_mul_inv,div_le_one hd']
    exact le_add_of_nonneg_right zero_le_one
  rw [mul_inv_cancel_right₀ hd'.ne']
  exact add_le_add_right (le_max_left _ _) _

private theorem exponential {k : ℕ} {c : ℝ} (hk : (k:ℝ) ≤ c) (n : ℕ) :
    (2:ℝ)^(k*n) ≤ Real.exp (c*n) := by
  have he : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  refine (pow_le_pow_left₀ zero_le_two he _).trans ?_
  rw [← Real.exp_nat_mul,mul_one,Nat.cast_mul,Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _)

private theorem dyadic (a : ℝ) : ∃ b : ℕ, ∀ n : ℕ, Real.exp (a*n) ≤ (2:ℝ)^(b*n) := by
  obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt (Real.exp a) (show (1:ℝ) < 2 by norm_num)
  refine ⟨b,fun n => ?_⟩
  rw [mul_comm a,Real.exp_nat_mul,pow_mul]
  exact pow_le_pow_left₀ (Real.exp_nonneg _) hb.le _

variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
    {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K]
    (φ : ι → τ) (D Y : Raw ι K) (R : Raw τ K)
local notation "X" => Raw.merge φ D

/-- The same extension and program bounds work for every term and
every seed partition at every sufficiently large length. -/
theorem lift_program (S : Finset (FinitePlace K))
    (V : InfinitePlace K ⊕ ↥S → ∀ n, (R.power n).Index → K)
    (hHigh : ∀ (L : Type u) [Field L] [NumberField L] [Algebra K L], High L φ D Y R V)
    (d e : ℕ) (F : Finset (𝓞 K)) {H W ε : ℝ} (hε : 0 < ε) (hD : (Fintype.card D.Index:ℝ) ≤ Real.exp W) :
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (b t N : ℕ) (G : Finset (𝓞 K)),
      ∀ n ≥ N, (∀ w : InfinitePlace K,
        ∑ y, ‖w.embedding ((R.power n).val y - V (.inl w) n y)‖^2 ≤ Real.exp (-(2*H+W+3)*n)) →
      ∀ (s : List (List (Fin n))) (M : Raw.Maps X R n) (α : K),
        Raw.Factors s d F M → Raw.DyadicBound e n α →
        ∃ Q : ((R.power n).Index → K) → (D.power n).Index → L,
          (∀ x, IntegralForm (fun z => Q z x)) ∧
          (∀ (w : InfinitePlace K) x, ‖lift L w (first K L) (Q (R.power n).val x) -
            w.embedding (α * Raw.response M (pad φ D x))‖ ≤ Real.exp (-H*n)) ∧
          (∀ w i, i ≠ first K L → ∀ x, ‖lift L w i (Q (R.power n).val x - Q (V (.inl w) n) x)‖ ≤
            Real.exp ((3-H)*n)) ∧
          ∀ w, Sim D Y s t G (Real.exp (ε*n)) (2^(b*n)) (Q (V w n)) := by
  classical
  obtain ⟨a,ha,hcoarse⟩ := Raw.coarse_maps X R F
  obtain ⟨l,hl⟩ := Raw.power_entry_bound R
  let c := a+e+l+Fintype.card R.Index
  have he : (e:ℝ) ≤ c := by dsimp only [c]; linarith
  have hl' : (l:ℝ) ≤ c := by dsimp only [c]; linarith
  have ha' : a ≤ c := by dsimp only [c]; linarith
  have hc : 0 ≤ c := ha.trans ha'
  have hR : (Fintype.card R.Index:ℝ) ≤ Real.exp c := by
    have ht : (Fintype.card R.Index:ℝ) ≤ c := by dsimp only [c]; linarith
    linarith only [ht,Real.add_one_le_exp c]
  obtain ⟨θ,B,hθ,hθ',hB,hsmall,hlarge⟩ := parameters hc (Nat.cast_nonneg (α:=ℝ) (Fintype.card τ)) H
  obtain ⟨z,hz⟩ := exists_nat_gt (B/θ+1)
  obtain ⟨L,h₁,h₂,h₃,hdeg⟩ := exists_large K z
  letI := h₁
  letI := h₂
  letI := h₃
  have hd : B < ((finrank K L:ℝ)-1)*θ := (div_lt_iff₀ hθ).mp
    (lt_sub_iff_add_lt.mpr (hz.trans (Nat.cast_lt.mpr hdeg)))
  obtain ⟨p⟩ := exists_rounding K L hd
  obtain ⟨k,hk,hsim⟩ := hHigh L ε hε (p.start+d+1)
  obtain ⟨J,hJ⟩ := arch_alphabet K (3*k) c
  let A := alphabet p (3*k) c ∪ J.image (algebraMap (𝓞 K) (𝓞 L))
  obtain ⟨b',t,N,G,hs⟩ := hsim A
  obtain ⟨b,hb⟩ := dyadic (1+c+b')
  let r := Fintype.card (InfinitePlace K)*finrank K L
  refine ⟨L,h₁,h₂,h₃,b,t,N+k+r,G,fun n hn hv s M α hM hα => ?_⟩
  have hK : (r:ℝ) ≤ Real.exp n := by
    have hh : (r:ℝ) ≤ n := Nat.cast_le.mpr (by omega)
    linarith only [hh,Real.add_one_le_exp (n:ℝ)]
  obtain ⟨P,T,hP,hk',rfl,hT⟩ := hcoarse hM k (by omega) (by omega) (by omega)
  have ht (i : Entry X R P) (σ : K →+* ℂ) : ‖σ (entries X R P T i:K)‖ ≤ Real.exp (c*P.length i.1.1) :=
    (hT _ _ _ _ σ).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg _)))
  have hj (i : Entry X R P) : algebraMap (𝓞 K) (𝓞 L) (entries X R P T i) ∈ A := by
    refine Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hJ _ (fun σ => (ht i σ).trans ?_)))
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hk' _).2) hc)
  obtain ⟨Q,hq,hf,ho,hq'⟩ := simulate_term φ D Y R P p T α (fun w => V w n) (by omega)
    hc hB hθ.le hθ' hθ' hsmall hlarge (fun j => (show p.start ≤ k by omega).trans (hk' j).1)
    (fun j => (hk' j).2) hK hD hR (fun w i => ht i w.embedding)
    (fun w => (hα.2 _).trans (exponential he n)) (fun w y => (hl n _ y).trans (exponential hl' n))
    hv Finset.subset_union_left hj (hs n (by omega) s P hP hk')
  refine ⟨Q,hq,hf,ho,fun w => (hq' w).mono le_rfl (Finset.Subset.refl _) ?_ ?_⟩
  · exact (mul_div_cancel₀ _ (by positivity)).le
  rw [← Real.exp_add,← add_mul]
  exact hb n

end
end ZilberPink.Spectrum.Lift
