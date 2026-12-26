import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Minimal
import Mathlib.Order.WellQuasiOrder
import ZilberPink.Spectrum.Comparison
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Data.Fintype.EquivFin

/-!
# Batching chunks of nonnegative total weight

The grouping step in §A5 of OpenAI's *Adelic comparison for tensors
and Hodge filtrations* uses Gordan's lemma. Here Dickson's lemma
applies to the multiplicities together with one coordinate recording
the total weight. Removing a minimal group then leaves nonnegative
weight, even if individual chunks have negative weights.
-/

namespace ZilberPink.Spectrum.ChunkGrouping
variable {σ : Type*}

theorem generators [Finite σ] (w : σ → ℤ) :
    ∃ G : Finset (Multiset σ), (∀ g ∈ G, g ≠ 0 ∧ 0 ≤ (g.map w).sum) ∧
      ∀ t : Multiset σ, 0 ≤ (t.map w).sum →
        ∃ d : Multiset (Multiset σ), (∀ g ∈ d, g ∈ G) ∧ d.sum = t := by
  classical
  let code (t : Multiset σ) : Option σ → ℕ := fun i =>
    i.elim (t.map w).sum.toNat (fun a => t.count a)
  let P (x : Option σ → ℕ) := ∃ t : Multiset σ, t ≠ 0 ∧ 0 ≤ (t.map w).sum ∧ code t = x
  let I := {x : Option σ → ℕ // Minimal P x}
  letI : Fintype I := (WellQuasiOrderedLE.finite_of_isAntichain (setOf_minimal_antichain P)).fintype
  have h : ∀ i : I, P i.val := fun i => i.property.1
  choose g hne hw hc using h
  let G := Finset.univ.image g
  refine ⟨G, ?_, fun t ht => ?_⟩
  · intro b hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨hne i, hw i⟩
  induction n : t.card using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    by_cases hz : t = 0
    · exact ⟨0, by simp, by simp [hz]⟩
    obtain ⟨x, hx, hm⟩ := exists_minimal_le_of_wellFoundedLT P (code t) ⟨t, hz, ht, rfl⟩
    let i : I := ⟨x, hm⟩
    have he : code (g i) ≤ code t := (hc i).le.trans hx
    have hle : g i ≤ t := Multiset.le_iff_count.mpr (fun a => he (some a))
    have hs : ((g i).map w).sum.toNat ≤ (t.map w).sum.toNat := he none
    obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp hle
    have hw' : 0 ≤ (u.map w).sum := by
      rw [hu, Multiset.map_add, Multiset.sum_add] at hs ht
      omega
    have hlt : u.card < t.card := by
      rw [hu, Multiset.card_add]
      exact Nat.lt_add_of_pos_left (Multiset.card_pos.mpr (hne i))
    obtain ⟨d, hd, heq⟩ := ih u.card (by omega) u hw' rfl
    refine ⟨g i ::ₘ d, ?_, by rw [Multiset.sum_cons, heq, hu]⟩
    intro b hb
    rcases Multiset.mem_cons.mp hb with rfl | hb
    · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    exact hd b hb

private theorem clear_weights [Finite σ] (w : σ → ℚ) :
    ∃ w' : σ → ℤ, ∀ t : Multiset σ, 0 ≤ (t.map w').sum ↔ 0 ≤ (t.map w).sum := by
  classical
  letI := Fintype.ofFinite σ
  let D := ∏ i, (w i).den
  have hp : 0 < D := Finset.prod_pos (fun i _ => (w i).den_pos)
  let a (i : σ) := ∏ j ∈ Finset.univ.erase i, (w j).den
  let w' (i : σ) := (w i).num * (a i : ℤ)
  have hi (i : σ) : (w' i : ℚ) = w i * D := by
    have he : (w i).den * a i = D := Finset.mul_prod_erase _ (fun j => (w j).den) (Finset.mem_univ i)
    rw [← he, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num]
    simp [w']
  refine ⟨w', fun t => ?_⟩
  have ht : ((t.map w').sum : ℚ) = (t.map w).sum * D := by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons i t ih => rw [Multiset.map_cons, Multiset.sum_cons, Int.cast_add, Multiset.map_cons,
        Multiset.sum_cons, hi, ih, add_mul]
  rw [← Int.cast_nonneg_iff (R := ℚ), ht, mul_nonneg_iff_of_pos_right (Nat.cast_pos.mpr hp)]

theorem generators_rat [Finite σ] (w : σ → ℚ) :
    ∃ G : Finset (Multiset σ), (∀ g ∈ G, g ≠ 0 ∧ 0 ≤ (g.map w).sum) ∧
      ∀ t : Multiset σ, 0 ≤ (t.map w).sum →
        ∃ d : Multiset (Multiset σ), (∀ g ∈ d, g ∈ G) ∧ d.sum = t := by
  obtain ⟨w', h⟩ := clear_weights w
  simpa only [h] using generators w'

/-- Batch identical objects without splitting any of them. -/
theorem batch (G : Finset σ) (m : ℕ) (hm : 0 < m) (d : Multiset σ) (hd : ∀ g ∈ d, g ∈ G) :
    ∃ u v : Multiset σ, (∀ g ∈ u, g ∈ G) ∧ (∀ g ∈ v, g ∈ G) ∧
      v.card ≤ G.card * (m - 1) ∧ d = m • u + v := by
  classical
  induction n : d.card using Nat.strong_induction_on generalizing d with
  | _ n ih =>
    by_cases h : ∀ g ∈ G, d.count g < m
    · refine ⟨0, d, by simp, hd, ?_, by simp⟩
      rw [← Multiset.sum_count_eq_card hd]
      simpa using Finset.sum_le_sum (s := G) (fun g hg => Nat.le_pred_of_lt (h g hg))
    push Not at h
    obtain ⟨g, hg, hc⟩ := h
    have hl : m • ({g} : Multiset σ) ≤ d := Multiset.le_iff_count.mpr fun i => by
      rw [Multiset.count_nsmul, Multiset.count_singleton]
      split <;> simp_all
    obtain ⟨s, hs⟩ := Multiset.le_iff_exists_add.mp hl
    have hlt : s.card < d.card := by
      rw [hs, Multiset.card_add, Multiset.card_nsmul, Multiset.card_singleton, mul_one]
      exact Nat.lt_add_of_pos_left hm
    obtain ⟨u, v, hu, hv, hb, he⟩ := ih _ (by omega) s (fun i hi => hd i (by simp [hs, hi])) rfl
    refine ⟨{g} + u, v, ?_, hv, hb, ?_⟩
    · simpa using And.intro hg hu
    rw [hs, he, nsmul_add, add_assoc]

/-- One set of generators works for every batch size. Each main term
uses at least `m` letters. Only the unbatched remainder has bounded size. -/
theorem batches [Finite σ] (w : σ → ℤ) :
    ∃ G : Finset (Multiset σ), (∀ g ∈ G, g ≠ 0 ∧ 0 ≤ (g.map w).sum) ∧
      ∀ (m : ℕ), 0 < m → ∀ t : Multiset σ, 0 ≤ (t.map w).sum →
        ∃ u v : Multiset (Multiset σ), (∀ g ∈ u, g ∈ G) ∧ (∀ g ∈ v, g ∈ G) ∧
          v.card ≤ G.card * (m - 1) ∧ (u.map (fun g => m • g)).sum + v.sum = t := by
  obtain ⟨G, hG, hg⟩ := generators w
  refine ⟨G, hG, fun m hm t ht => ?_⟩
  obtain ⟨d, hd, he⟩ := hg t ht
  obtain ⟨u, v, hu, hv, hb, heq⟩ := batch G m hm d hd
  refine ⟨u, v, hu, hv, hb, ?_⟩
  rw [heq, Multiset.sum_add, Multiset.sum_nsmul] at he
  rw [Multiset.sum_map_nsmul (f := fun g => g), Multiset.map_id', he]

theorem batches_rat [Finite σ] (w : σ → ℚ) :
    ∃ G : Finset (Multiset σ), (∀ g ∈ G, g ≠ 0 ∧ 0 ≤ (g.map w).sum) ∧
      ∀ (m : ℕ), 0 < m → ∀ t : Multiset σ, 0 ≤ (t.map w).sum →
        ∃ u v : Multiset (Multiset σ), (∀ g ∈ u, g ∈ G) ∧ (∀ g ∈ v, g ∈ G) ∧
          v.card ≤ G.card * (m - 1) ∧ (u.map (fun g => m • g)).sum + v.sum = t := by
  obtain ⟨w', h⟩ := clear_weights w
  simpa only [h] using batches w'

end ZilberPink.Spectrum.ChunkGrouping

/-!
## Strict spectral comparison for products of weighted chunks

In §A5 of OpenAI's *Adelic comparison for tensors and Hodge
filtrations*, the total weight of a sequence can be nonnegative
even if some individual weights are negative. Strict comparison
on a finite system of generators bounds the copy count for every
power of each generator. Batching these powers makes the exponential
rate per unit of length arbitrarily small.
-/

namespace ZilberPink.Spectrum
variable {σ S : Type*} [CommSemiring S] {R : S → S → Prop}

namespace ChunkGrouping

private theorem length_pos (l : σ → ℕ) (hl : ∀ i, 0 < l i)
    (g : Multiset σ) (hg : g ≠ 0) : 0 < (g.map l).sum := by
  induction g using Multiset.induction_on with
  | empty => exact (hg rfl).elim
  | cons i g _ => simpa using (hl i).trans_le (Nat.le_add_right (l i) (g.map l).sum)

private theorem card_le_length (l : σ → ℕ) (hl : ∀ i, 0 < l i)
    (d : Multiset (Multiset σ)) (hd : ∀ g ∈ d, g ≠ 0) :
    d.card ≤ (d.sum.map l).sum := by
  induction d using Multiset.induction_on with
  | empty => simp
  | cons g d ih =>
    have hg := length_pos l hl g (hd g (by simp))
    have hu := ih (fun g h => hd g (Multiset.mem_cons_of_mem h))
    simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.map_add, Multiset.sum_add]
    rw [Nat.add_comm d.card]
    exact Nat.add_le_add hg hu

private theorem sum_batches (m : ℕ) (d : Multiset (Multiset σ)) :
    (d.map (fun g => m • g)).sum = (m • d).sum := by
  rw [Multiset.sum_nsmul]
  induction d using Multiset.induction_on with
  | empty => simp
  | cons g d ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih, smul_add]

private theorem generator_bound (h : Bounded R) (G : Finset (Multiset σ))
    (l : σ → ℕ) (A : σ → S) (b : S) (hb : R 1 b)
    (hf : ∀ g ∈ G, ∀ f : S →+* ℝ, MonotoneMap R f → f (g.map A).prod < f (b^(g.map l).sum)) :
    ∃ c : ℕ, 0 < c ∧ ∀ g ∈ G, ∀ n : ℕ, R ((n • g).map A).prod ((c:S)*b^((n • g).map l).sum) := by
  classical
  have he (g : G) := h.power_bound (by simpa using h.pow hb (g.val.map l).sum) (hf g.val g.property)
  choose k hk using he
  let c := Finset.univ.sup k + 1
  refine ⟨c, Nat.zero_lt_succ _, fun g hg n => ?_⟩
  let i : G := ⟨g, hg⟩
  have hi : k i ≤ c := (Finset.le_sup (Finset.mem_univ i)).trans (Nat.le_succ _)
  have hu := h.trans (hk i n) (h.mul (h.nat hi) ((b^(g.map l).sum)^n))
  rw [Multiset.map_nsmul, Multiset.map_nsmul, Multiset.prod_nsmul, Multiset.sum_nsmul,
    Nat.nsmul_eq_mul, Nat.mul_comm, pow_mul]
  exact hu

/-- It suffices to check strict spectral comparison on the generators.
The same finite set of comparisons then works at every length. -/
theorem bound_of_generators {T : Type*} [AddCommMonoid T] [LinearOrder T] [IsOrderedAddMonoid T]
    (h : Bounded R) (w : σ → T) (l : σ → ℕ) (hl : ∀ i, 0 < l i)
    (A : σ → S) (b : S) (hb : R 1 b) (G : Finset (Multiset σ))
    (hG : ∀ g ∈ G, g ≠ 0 ∧ 0 ≤ (g.map w).sum)
    (hd : ∀ t : Multiset σ, 0 ≤ (t.map w).sum →
      ∃ d : Multiset (Multiset σ), (∀ g ∈ d, g ∈ G) ∧ d.sum = t)
    (hf : ∀ g ∈ G, ∀ f : S →+* ℝ, MonotoneMap R f → f (g.map A).prod < f (b^(g.map l).sum))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : Finset (Multiset σ × ℕ), ∃ C : ℕ, 0 < C ∧
      (∀ p ∈ H, p.1 ≠ 0 ∧ 0 ≤ (p.1.map w).sum ∧ 0 < p.2 ∧
        R (p.1.map A).prod ((p.2:S)*b^(p.1.map l).sum)) ∧
      ∀ t : Multiset σ, 0 ≤ (t.map w).sum →
        ∃ d : Multiset (Multiset σ × ℕ), (∀ p ∈ d, p ∈ H) ∧ (d.map Prod.fst).sum = t ∧
          ((d.map Prod.snd).prod:ℝ) ≤ (C:ℝ)*Real.exp (ε*(t.map l).sum) := by
  classical
  obtain ⟨c, hc, hs⟩ := generator_bound h G l A b hb hf
  have hc' : 1 ≤ (c:ℝ) := by exact_mod_cast (show 1 ≤ c from hc)
  have he : 1 < Real.exp ε := by simpa using Real.exp_lt_exp.mpr hε
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (c:ℝ) he
  have hm' : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact hc'.not_gt (by simpa using hm))
  let block (n : ℕ) (g : Multiset σ) := (n • g, c)
  let H := G.image (block m) ∪ G.image (block 1)
  let k := G.card * (m-1)
  refine ⟨H, c^k, pow_pos hc _, ?_, fun t ht => ?_⟩
  · intro p hp
    have aux (n : ℕ) (hn : 0 < n) (hp : p ∈ G.image (block n)) :
        p.1 ≠ 0 ∧ 0 ≤ (p.1.map w).sum ∧ 0 < p.2 ∧
          R (p.1.map A).prod ((p.2:S)*b^(p.1.map l).sum) := by
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hne, hw⟩ := hG g hg
      refine ⟨?_, ?_, hc, hs g hg n⟩
      · exact Multiset.card_pos.mp (by
          change 0 < (n • g).card
          rw [Multiset.card_nsmul]
          exact Nat.mul_pos hn (Multiset.card_pos.mpr hne))
      · change 0 ≤ ((n • g).map w).sum
        rw [Multiset.map_nsmul, Multiset.sum_nsmul]
        exact nsmul_nonneg hw n
    exact (Finset.mem_union.mp hp).elim (aux m hm') (aux 1 (by decide))
  obtain ⟨d, hd', hdt⟩ := hd t ht
  obtain ⟨u, v, hu, hv, hk, heq⟩ := batch G m hm' d hd'
  have hL : m*u.card ≤ (t.map l).sum := by
    rw [← hdt]
    refine le_trans ?_ (card_le_length l hl d fun g hg => (hG g (hd' g hg)).1)
    rw [heq, Multiset.card_add, Multiset.card_nsmul]
    exact Nat.le_add_right _ _
  refine ⟨u.map (block m) + v.map (block 1), ?_, ?_, ?_⟩
  · intro p hp
    rcases Multiset.mem_add.mp hp with hp | hp
    · obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp hp
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hu g hg))
    · obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp hp
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hv g hg))
  · rw [← hdt, heq, Multiset.map_add, Multiset.sum_add, Multiset.sum_add,
      Multiset.map_map, Multiset.map_map]
    change (u.map (fun g => m • g)).sum + (v.map (fun g => 1 • g)).sum = _
    rw [sum_batches, sum_batches, one_smul]
  · have hu' : (c:ℝ)^u.card ≤ Real.exp (ε*(t.map l).sum) := by
      rw [mul_comm ε, Real.exp_nat_mul]
      refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hm.le _).trans ?_
      rw [← pow_mul]
      exact pow_le_pow_right₀ he.le hL
    have hv' : (c:ℝ)^v.card ≤ (c:ℝ)^k := pow_le_pow_right₀ hc' hk
    rw [Multiset.map_add, Multiset.prod_add, Multiset.map_map, Multiset.map_map]
    simp only [Function.comp_def, block, Multiset.map_const', Multiset.prod_replicate,
      Nat.cast_mul, Nat.cast_pow]
    rw [mul_comm ((c:ℝ)^u.card)]
    exact mul_le_mul hv' hu' (by positivity) (by positivity)

end ChunkGrouping

/-- For a finite list with rational weights, a finite set of
comparisons covers every multiset of nonnegative total weight,
including the empty one. Copy counts multiply across blocks. -/
theorem Bounded.chunk_bound [Finite σ] (h : Bounded R)
    (w : σ → ℚ) (l : σ → ℕ) (hl : ∀ i, 0 < l i) (A : σ → S) (b : S) (hb : R 1 b)
    (hf : ∀ v : Multiset σ, v ≠ 0 → 0 ≤ (v.map w).sum →
      ∀ f : S →+* ℝ, MonotoneMap R f → f (v.map A).prod < f (b^(v.map l).sum))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : Finset (Multiset σ × ℕ), ∃ C : ℕ, 0 < C ∧
      (∀ p ∈ H, p.1 ≠ 0 ∧ 0 ≤ (p.1.map w).sum ∧ 0 < p.2 ∧
        R (p.1.map A).prod ((p.2:S)*b^(p.1.map l).sum)) ∧
      ∀ t : Multiset σ, 0 ≤ (t.map w).sum →
        ∃ d : Multiset (Multiset σ × ℕ), (∀ p ∈ d, p ∈ H) ∧ (d.map Prod.fst).sum = t ∧
          ((d.map Prod.snd).prod:ℝ) ≤ (C:ℝ)*Real.exp (ε*(t.map l).sum) := by
  obtain ⟨G, hG, hd⟩ := ChunkGrouping.generators_rat w
  exact ChunkGrouping.bound_of_generators h w l hl A b hb G hG hd
    (fun g hg => hf g (hG g hg).1 (hG g hg).2) hε

/-- The same block comparison for integer weights. -/
theorem Bounded.chunk_bound_int [Finite σ] (h : Bounded R)
    (w : σ → ℤ) (l : σ → ℕ) (hl : ∀ i, 0 < l i) (A : σ → S) (b : S) (hb : R 1 b)
    (hf : ∀ v : Multiset σ, v ≠ 0 → 0 ≤ (v.map w).sum →
      ∀ f : S →+* ℝ, MonotoneMap R f → f (v.map A).prod < f (b^(v.map l).sum))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : Finset (Multiset σ × ℕ), ∃ C : ℕ, 0 < C ∧
      (∀ p ∈ H, p.1 ≠ 0 ∧ 0 ≤ (p.1.map w).sum ∧ 0 < p.2 ∧
        R (p.1.map A).prod ((p.2:S)*b^(p.1.map l).sum)) ∧
      ∀ t : Multiset σ, 0 ≤ (t.map w).sum →
        ∃ d : Multiset (Multiset σ × ℕ), (∀ p ∈ d, p ∈ H) ∧ (d.map Prod.fst).sum = t ∧
          ((d.map Prod.snd).prod:ℝ) ≤ (C:ℝ)*Real.exp (ε*(t.map l).sum) := by
  obtain ⟨G, hG, hd⟩ := ChunkGrouping.generators w
  exact ChunkGrouping.bound_of_generators h w l hl A b hb G hG hd
    (fun g hg => hf g (hG g hg).1 (hG g hg).2) hε

end ZilberPink.Spectrum

/-!
## A finite table of block comparisons

The table is fixed before the sequence is given. Its layout uses
whole chunks, which may occur at nonconsecutive positions, as in
§A5 of OpenAI's *Adelic comparison for tensors and Hodge filtrations*.
Equality of multisets accounts for repeated occurrences.
-/

namespace ZilberPink.Spectrum
variable {σ S : Type*}

private theorem enumerate (v : Multiset σ) : Finset.univ.val.map v.toList.get = v := by
  rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]

@[to_additive]
private theorem prod_entries {T : Type*} [CommMonoid T] {n : ℕ} (a : Fin n → σ) (f : σ → T) :
    ((Finset.univ.val.map a).map f).prod = ∏ i, f (a i) := by
  rw [Multiset.map_map]
  rfl

/-- Each row gives a finite word, its total length, and its positive
copy count. Every eligible sequence is a rearrangement of rows from
the same table, with a uniform bound on the product of the counts. -/
theorem Bounded.chunk_layout [CommSemiring S] {R : S → S → Prop} [Finite σ] (h : Bounded R)
    (w : σ → ℚ) (l : σ → ℕ) (hl : ∀ i, 0 < l i) (A : σ → S) (b : S) (hb : R 1 b)
    (hf : ∀ v : Multiset σ, v ≠ 0 → 0 ≤ (v.map w).sum →
      ∀ f : S →+* ℝ, MonotoneMap R f → f (v.map A).prod < f (b^(v.map l).sum))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (t : ℕ) (p L c : Fin t → ℕ) (a : ∀ j, Fin (p j) → σ),
      (∀ j, 0 < L j ∧ 0 < c j ∧ L j = ∑ i, l (a j i) ∧
        R (∏ i, A (a j i)) ((c j:S) * b ^ L j)) ∧
      ∃ C : ℕ, 0 < C ∧ ∀ (q : ℕ) (u : Fin q → σ), 0 ≤ ∑ i, w (u i) →
        ∃ (r : ℕ) (k : Fin r → Fin t),
          Finset.univ.val.map u = ∑ j, Finset.univ.val.map (a (k j)) ∧
          ((∏ j, c (k j) : ℕ) : ℝ) ≤ C * Real.exp (ε * (∑ i, l (u i) : ℕ)) := by
  classical
  obtain ⟨H, C, hC, hH, hd⟩ := h.chunk_bound w l hl A b hb hf hε
  let t := Fintype.card H
  let e : Fin t ≃ H := (Fintype.equivFin H).symm
  let v (j : Fin t) := (e j).val
  let p (j : Fin t) := (v j).1.toList.length
  let a (j : Fin t) : Fin (p j) → σ := (v j).1.toList.get
  let L (j : Fin t) := ((v j).1.map l).sum
  let c (j : Fin t) := (v j).2
  have ha (j : Fin t) : Finset.univ.val.map (a j) = (v j).1 := enumerate _
  refine ⟨t, p, L, c, a, ?_, C, hC, fun q u hu => ?_⟩
  · intro j
    obtain ⟨hne, _, hc, hr⟩ := hH (v j) (e j).property
    obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero hne
    have hL : 0 < L j := (hl i).trans_le
      (Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem l hi))
    refine ⟨hL, hc, ?_, ?_⟩
    · rw [← sum_entries, ha]
    · rw [← prod_entries, ha]
      exact hr
  obtain ⟨d, hmem, hsum, hprod⟩ := hd (Finset.univ.val.map u) (by rwa [sum_entries])
  have hrow (j : Fin d.toList.length) : d.toList.get j ∈ H := by
    apply hmem
    exact Multiset.mem_toList.mp (List.get_mem _ _)
  let k (j : Fin d.toList.length) := e.symm ⟨d.toList.get j, hrow j⟩
  have hk (j : Fin d.toList.length) : v (k j) = d.toList.get j := by simp [v, k]
  refine ⟨_, k, ?_, ?_⟩
  · simp only [ha, hk]
    rw [← sum_entries, enumerate, hsum]
  · simp only [c, hk]
    rw [← prod_entries, enumerate, ← sum_entries]
    exact hprod

end ZilberPink.Spectrum
