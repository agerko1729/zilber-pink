import ZilberPink.ModularValuationPrime

/-! Constructing integral pole positions and denominators from two families of primes. -/

namespace ZilberPink.Legendre.ModularValuation

open CM Set Function Filter
open scoped Topology
noncomputable section

private theorem large_primes (I : Type) [Fintype I] (B : ℕ) :
    ∃ f : I → ℕ, Injective f ∧ ∀ i, (f i).Prime ∧ B < f i := by
  have hu : {p : ℕ | p.Prime ∧ B < p}.Infinite := by
    intro h
    obtain ⟨b,hb⟩ := h.bddAbove
    obtain ⟨p,hp,hq⟩ := Nat.exists_infinite_primes (B+b+1)
    have : p ≤ b := hb ⟨hq,by omega⟩
    omega
  letI : Infinite {p : ℕ // p.Prime ∧ B < p} := hu.to_subtype
  let f := Infinite.natEmbedding {p : ℕ // p.Prime ∧ B < p}
  let g := Fintype.equivFin I
  exact ⟨fun i => (f (g i).val).val,Subtype.val_injective.comp
    (f.injective.comp (Fin.val_injective.comp g.injective)),fun i => (f (g i).val).property⟩

private theorem divides {I : Type} {f : I → ℕ} (hi : Injective f) (hp : ∀ i, (f i).Prime)
    (s : Finset I) (i : I) : f i ∣ ∏ k ∈ s, f k ↔ i ∈ s := by
  rw [(Nat.prime_iff.mp (hp i)).dvd_finsetProd_iff]
  refine ⟨?_,fun h => ⟨i,h,dvd_rfl⟩⟩
  rintro ⟨k,hk,h⟩
  rwa [hi ((Nat.prime_dvd_prime_iff_eq (hp i) (hp k)).mp h)]

structure ArrayData (I : Type) where
  a : I → ℕ
  d : I → ℕ
  ha : ∀ k, 0 < a k
  hd : ∀ k, 0 < d k
  inj : Injective a
  pairs : ∀ i j, ∃ p : ℕ, p.Prime ∧ (∀ k, a k < p) ∧ ∀ k, p ∣ d k ↔ k = i ∨ k = j
  triples : ∀ i j, ∃ q : ℕ, q.Prime ∧ (∀ k, q ∣ a k ↔ k = i ∨ k = j) ∧ ∀ k, q ∣ d k ↔ k = i

theorem exists_array (I : Type) [Finite I] : Nonempty (ArrayData I) := by
  classical
  letI := Fintype.ofFinite I
  obtain ⟨q,hq,hq'⟩ := large_primes (I × I) 0
  let s := fun k : I => Finset.univ.filter (fun u : I × I => k = u.1 ∨ k = u.2)
  let a := fun k => ∏ u ∈ s k, q u
  have h₁ (k i j) : q (i,j) ∣ a k ↔ k = i ∨ k = j := by
    simpa only [s,a,Finset.mem_filter,Finset.mem_univ,true_and] using
      divides hq (fun i => (hq' i).1) (s k) (i,j)
  have ha (k) : 0 < a k := Finset.prod_pos fun u _ => (hq' u).2
  have hi : Injective a := by
    intro k l he
    have ht := (h₁ k k k).mpr (Or.inl rfl)
    rw [he,h₁,or_self] at ht
    exact ht.symm
  obtain ⟨B,hB⟩ := Finite.exists_le a
  obtain ⟨C,hC⟩ := Finite.exists_le q
  obtain ⟨p,hp,hp'⟩ := large_primes (I × I) (B+C)
  have hh (i j) : q i < p j := by have := hC i;have := (hp' j).2;omega
  let R : Bool × (I × I) → ℕ := fun u => if u.1 then p u.2 else q u.2
  have hR : Injective R := by
    rintro ⟨b,i⟩ ⟨c,j⟩ he
    cases b <;> cases c
    · exact congrArg (Prod.mk false) (hq he)
    · exact ((hh i j).ne he).elim
    · exact ((hh j i).ne' he).elim
    · exact congrArg (Prod.mk true) (hp he)
  have hR' : ∀ k, (R k).Prime := by
    rintro ⟨b,i⟩
    cases b
    · exact (hq' i).1
    exact (hp' i).1
  let t := fun k : I => Finset.univ.filter (fun u : Bool × (I × I) =>
    k = u.2.1 ∨ (u.1 = true ∧ k = u.2.2))
  let d := fun k => ∏ u ∈ t k, R u
  have hd (k) : 0 < d k := Finset.prod_pos fun u _ => (hR' u).pos
  refine ⟨a,d,ha,hd,hi,fun i j => ?_,fun i j => ?_⟩
  · refine ⟨p (i,j),(hp' (i,j)).1,fun k => ?_,fun k => ?_⟩
    · have := hB k;have := (hp' (i,j)).2;omega
    simpa [t,R,d] using divides hR hR' (t k) (true,i,j)
  refine ⟨q (i,j),(hq' (i,j)).1,fun k => h₁ k i j,fun k => ?_⟩
  simpa [t,R,d] using divides hR hR' (t k) (false,i,j)

end
end ZilberPink.Legendre.ModularValuation
