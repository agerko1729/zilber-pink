import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import ZilberPink.Spectrum.Boundary.Types
import ZilberPink.Spectrum.Boundary.Blocks

/-!
# Regrouping whole chunks

Match occurrences of each label, retaining the internal order of every
chunk. Its positions need not be consecutive in the original word.

The final result gives the simulation in §A5 of OpenAI,
*Adelic comparison for tensors and Hodge filtrations*,
from strict spectral comparison.
-/

namespace ZilberPink.Spectrum.ChunkGrouping
variable {σ : Type*} {q n r : ℕ}

private theorem map_eq_sum {I : Type*} [Fintype I] (a : I → σ) :
    Finset.univ.val.map a = ∑ i, ({a i} : Multiset σ) := by
  rw [← Multiset.sum_map_singleton (Finset.univ.val.map a), Multiset.map_map]
  rfl

private theorem matching {I J : Type*} [Fintype I] [Fintype J]
    (a : I → σ) (b : J → σ) (h : Finset.univ.val.map a = Finset.univ.val.map b) :
    ∃ g : J ≃ I, ∀ j, a (g j) = b j := by
  classical
  have he (s : σ) : Fintype.card {j // b j = s} = Fintype.card {i // a i = s} := by
    have hc := congrArg (Multiset.count s) h.symm
    rw [Multiset.count_map, Multiset.count_map] at hc
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simp only [eq_comm (a := s)] at hc
    exact hc
  let e := fun s => Fintype.equivOfCardEq (he s)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

private theorem transport {K : Type*} (l : σ → ℕ) (u : ∀ k, (Fin (l k) → Fin n) → K)
    {s t : σ} (h : s = t) (f : Fin (l t) → Fin n) :
    u t f = u s (fun x => f (finCongr (congrArg l h) x)) := by
  subst s
  rfl

/-- Multiplicity equality suffices to construct a new arrangement
coarsening the old one and preserving every chunkwise product. -/
theorem regroup (K : Type*) [CommMonoid K] (l : σ → ℕ)
    (a : Fin q → σ) (E : (Σ i, Fin (l (a i))) ≃ Fin n)
    (p : Fin r → ℕ) (b : ∀ j, Fin (p j) → σ)
    (L : Fin r → ℕ) (e : ∀ j, (Σ i, Fin (l (b j i))) ≃ Fin (L j))
    (h : Finset.univ.val.map a = ∑ j, Finset.univ.val.map (b j)) :
    ∃ F : (Σ j, Fin (L j)) ≃ Fin n,
      (∀ i x y, (F.symm (E ⟨i,x⟩)).1 = (F.symm (E ⟨i,y⟩)).1) ∧
      ∀ u : ∀ k, (Fin (l k) → Fin n) → K,
        (∏ i, u (a i) (fun x => E ⟨i,x⟩)) = ∏ j, ∏ i, u (b j i) (fun x => F ⟨j,e j ⟨i,x⟩⟩) := by
  let J := Σ j, Fin (p j)
  let c (z : J) := b z.1 z.2
  have hc : Finset.univ.val.map a = Finset.univ.val.map c := by
    rw [h, map_eq_sum c, Fintype.sum_sigma]
    exact Finset.sum_congr rfl (fun j _ => map_eq_sum (b j))
  obtain ⟨g, hg⟩ := matching a c hc
  let T (z : J) := finCongr (congrArg l (hg z).symm)
  let A : (Σ z : J, Fin (l (c z))) ≃ (Σ j, Fin (L j)) :=
    (Equiv.sigmaAssoc (fun j i => Fin (l (b j i)))).trans (Equiv.sigmaCongrRight e)
  let B : (Σ z : J, Fin (l (c z))) ≃ (Σ i, Fin (l (a i))) := Equiv.sigmaCongr g T
  let F := A.symm.trans (B.trans E)
  have hf (z : J) (x : Fin (l (c z))) :
      F (A ⟨z,x⟩) = E ⟨g z,T z x⟩ := by
    change E (B (A.symm (A ⟨z,x⟩))) = _
    rw [A.symm_apply_apply]
    rfl
  refine ⟨F, ?_, fun u => ?_⟩
  · intro i
    obtain ⟨z, rfl⟩ := g.surjective i
    intro x y
    obtain ⟨x, rfl⟩ := (T z).surjective x
    obtain ⟨y, rfl⟩ := (T z).surjective y
    rw [← hf, ← hf, F.symm_apply_apply, F.symm_apply_apply]
    rfl
  rw [← g.prod_comp]
  trans ∏ z : J, u (c z) (fun x => F (A ⟨z,x⟩))
  · apply Finset.prod_congr rfl
    intro z _
    simp only [hf]
    exact transport l u (hg z).symm (fun x => E ⟨g z,x⟩)
  rw [Fintype.prod_sigma]
  rfl

end ZilberPink.Spectrum.ChunkGrouping

/-!
## Exact integral tables for a finite family

All restrictions use a common denominator. Taking a product over
blocks raises this denominator to the number of blocks and gives
one term for each tuple of local copy indices.
-/

namespace ZilberPink.Spectrum.Raw
open scoped NumberField
noncomputable section
variable {ι : Type} {K β : Type*} [Fintype ι] [DecidableEq ι] [Field K]
  (D Y : Raw ι K) (l c : β → ℕ) (A : ∀ j, (D.power (l j)).Index → K)

open private diagonal_table clear_table eval_scale from ZilberPink.Spectrum.IntegralMaps in
theorem exact_tables [NumberField K] [Finite β]
    (h : ∀ j, Tensor.ofRaw {D.power (l j) with val := A j} ≤ (c j : Tensor ι K) * Tensor.ofRaw Y ^ l j) :
    ∃ (M : ℕ) (F : Finset (𝓞 K)) (N : ∀ j, Fin (c j) → Maps D Y (l j)),
      0 < M ∧ (∀ j t i x y, N j t i x y ∈ F) ∧
      ∀ j x, A j x = (M:K)⁻¹ * ∑ t, response (N j t) x := by
  classical
  letI := Fintype.ofFinite β
  have hr (j) : Restr {D.power (l j) with val := A j} ((diagonal (c j)).times (Y.power (l j))) := by
    apply Tensor.restricts.mp
    rw [Tensor.times,Tensor.diagonal,Tensor.power]
    exact h j
  choose T hT using fun j => diagonal_table (hr j)
  let I := Σ j : β, Σ _ : Fin (c j), Σ i : ι, (D.power (l j)).site i × (Y.power (l j)).site i
  obtain ⟨m,hm,hz⟩ := clear_table (X := I) (fun ⟨j,t,i,x,y⟩ => T j t i x y)
  choose z hz using hz
  let N (j) (t : Fin (c j)) : Maps D Y (l j) := fun i x y => z ⟨j,t,i,x,y⟩
  refine ⟨m^Fintype.card ι,Finset.univ.image z,N,pow_pos hm _,
    fun j t i x y => Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩,fun j x => ?_⟩
  have he (t i y) : (N j t i (x i) y : K) = (m:K)*T j t i (x i) y := hz ⟨j,t,i,x i,y⟩
  have ha : A j x = ∑ t, (Y.power (l j)).eval (fun i y => T j t i (x i) y) := hT j x
  rw [Nat.cast_pow,eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hm.ne')),ha,Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by simp only [response,he,eval_scale]

private theorem transport {m n : ℕ} (h : m = n) {F : Finset (𝓞 K)} (N : Maps D Y m)
    (hN : ∀ i x y, N i x y ∈ F) :
    ∃ L : Maps D Y n, (∀ i x y, L i x y ∈ F) ∧
      ∀ x, response L x = response N (fun i t => x i (Fin.cast h t)) := by
  subst n
  exact ⟨N,hN,fun _ => rfl⟩

/-- Use an arbitrary table row in the matching power format on each block. -/
theorem assemble_tables {M : ℕ} {F : Finset (𝓞 K)} (N : ∀ j, Fin (c j) → Maps D Y (l j))
    (hN : ∀ j t i x y, N j t i x y ∈ F)
    (hA : ∀ j x, A j x = (M:K)⁻¹ * ∑ t, response (N j t) x)
    {n : ℕ} (P : Blocks n) (k : Fin P.q → β) (hk : ∀ j, l (k j) = P.length j) :
    ∃ L : Fin (∏ j, c (k j)) → Maps D Y n,
      (∀ s d, P.coarsens s → (∀ j, P.length j ≤ d) → ∀ t, Factors s d F (L t)) ∧
      ∀ x : (D.power n).Index, (∏ j, A (k j) (fun i t => x i (P.pos ⟨j,Fin.cast (hk j) t⟩))) =
        ((M:K)^P.q)⁻¹ * ∑ t, response (L t) x := by
  classical
  choose H hH he using fun j t => transport D Y (hk j) (N (k j) t) (hN (k j) t)
  let e : Fin (∏ j, c (k j)) ≃ (∀ j, Fin (c (k j))) := Fintype.equivOfCardEq (by simp)
  let L (t) := assemble P (fun j => H j (e t j))
  refine ⟨L,fun s d hs hd t => ⟨P,hs,hd,_,fun j => hH j (e t j),rfl⟩,fun x => ?_⟩
  let z (j : Fin P.q) : (D.power (l (k j))).Index := fun i t => x i (P.pos ⟨j,Fin.cast (hk j) t⟩)
  let f (j : Fin P.q) (t : Fin (c (k j))) := response (N (k j) t) (z j)
  have hl (t) : response (L t) x = ∏ j, f j (e t j) := by
    rw [show L t = assemble P (fun j => H j (e t j)) from rfl,response_assemble]
    exact Finset.prod_congr rfl fun j _ => he j (e t j) _
  change (∏ j, A (k j) (z j)) = _
  simp only [hA,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_fin,inv_pow,hl]
  rw [e.sum_comp (fun t => ∏ j, f j (t j)),← Fintype.prod_sum]

end
end ZilberPink.Spectrum.Raw

/-!
## Exact simulation of weighted products

In OpenAI, *Adelic comparison for tensors and Hodge filtrations*,
§A5, the chunks have rational weights, possibly negative.
A strict spectral comparison for products of nonnegative total
weight suffices. The maps here preserve even nonconsecutive
chunks. All terms share one positive scalar of the form M⁻ʳ,
where r is at most the length of the product.
-/

namespace ZilberPink.Spectrum.Raw
open scoped NumberField
noncomputable section

variable {ι σ : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
  [Field K] [NumberField K] [Finite σ]
  (D Y : Raw ι K) (l : σ → ℕ) (w : σ → ℚ) (A : ∀ j, (D.power (l j)).Index → K)

theorem chunk_simulation (hl : ∀ j, 0 < l j) (hy : Tensor.ofRaw Y ≠ 0)
    (strict : ∀ v : Multiset σ, v ≠ 0 → 0 ≤ (v.map w).sum →
      ∀ f : Tensor ι K →+* ℝ, MonotoneMap (· ≤ ·) f →
        f (v.map (fun i => Tensor.ofRaw (chunk D l A i))).prod < f (Tensor.ofRaw Y ^ (v.map l).sum))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (C d M : ℕ) (F : Finset (𝓞 K)), 0 < C ∧ 0 < M ∧
      ∀ {n q : ℕ} (u : Fin q → σ) (E : (Σ j : Fin q, Fin (l (u j))) ≃ Fin n),
        0 ≤ ∑ j, w (u j) →
        ∃ (r t : ℕ) (H : Fin t → Maps D Y n), r ≤ n ∧ (t:ℝ) ≤ C * Real.exp (ε*n) ∧
          (∀ s : List (List (Fin n)),
            (∀ v ∈ s, ∀ x ∈ v, ∀ y ∈ v, (E.symm x).1 = (E.symm y).1) →
            ∀ j, Factors s d F (H j)) ∧
          ∀ x, chunkVal D l A u E x = ((M:K)^r)⁻¹ * ∑ j, response (H j) x := by
  classical
  let a (i : σ) := Tensor.ofRaw (chunk D l A i)
  obtain ⟨t, p, L, c, v, hv, C, hC, hunif⟩ :=
    Tensor.bounded.chunk_layout w l hl a (Tensor.ofRaw Y) (Tensor.bounded.one hy) strict hε
  let e (j) : (Σ i : Fin (p j), Fin (l (v j i))) ≃ Fin (L j) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_sigma, Fintype.card_fin, (hv j).2.2.1])
  let a' (j) := chunkVal D l A (v j) (e j)
  have hb (j) : Tensor.ofRaw {D.power (L j) with val := a' j} ≤ (c j : Tensor ι K)*Tensor.ofRaw Y ^ L j := by
    change Tensor.ofRaw ⟨(D.power _).site, chunkVal _ _ _ _ _⟩ ≤ _
    rw [chunkVal_class]
    exact (hv j).2.2.2
  obtain ⟨M, F, T, hM, hT, htable⟩ := exact_tables D Y L c a' hb
  let d := Finset.univ.sup L
  refine ⟨C, d, M, F, hC, hM, ?_⟩
  intro n q u E hw
  obtain ⟨r, k, hperm, hcount⟩ := hunif q u hw
  obtain ⟨E', he, he'⟩ := ChunkGrouping.regroup K l u E (fun j => p (k j)) (fun j => v (k j))
    (fun j => L (k j)) (fun j => e (k j)) hperm
  let P : Blocks n := ⟨r, fun j => L (k j), E', fun j => (hv (k j)).1⟩
  obtain ⟨H, hH, hout⟩ := assemble_tables D Y L c a' T hT htable P k (fun _ => rfl)
  have hs : ∑ j, l (u j) = n := by simpa using Fintype.card_congr E
  have hs' : ∑ j, L (k j) = n := by simpa using Fintype.card_congr E'
  have hr : r ≤ n := by
    rw [← hs']
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => (show 1 ≤ L (k j) from (hv (k j)).1))
  refine ⟨r, _, H, hr, by simpa only [hs] using hcount, ?_, ?_⟩
  · intro s h
    refine hH s d ?_ (fun j => Finset.le_sup (f := L) (Finset.mem_univ (k j)))
    intro v hv' x hx y hy'
    have same (x y : Σ j : Fin q, Fin (l (u j))) (hxy : x.1 = y.1) :
        (E'.symm (E x)).1 = (E'.symm (E y)).1 := by
      obtain ⟨i, a⟩ := x
      obtain ⟨j, b⟩ := y
      change i = j at hxy
      subst j
      exact he i a b
    change (E'.symm x).1 = (E'.symm y).1
    simpa using same _ _ (h v hv' x hx y hy')
  · intro x
    exact (he' (fun i z => A i (fun j u => x j (z u)))).trans (hout x)

end
end ZilberPink.Spectrum.Raw
