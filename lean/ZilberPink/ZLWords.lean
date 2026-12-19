import ZilberPink.QJDrop
import ZilberPink.QKRadical
import ZilberPink.QTIterate

/-!
# Words in polynomial vector fields

For a fixed number of coordinates the first derivative word
nonzero at a point has length polynomial in the degree of
the test and the fields. No commutation law is required.
-/

namespace ZilberPink.Separation

open MvPolynomial PrimeChart
noncomputable section

variable {n : ℕ} {I : Type} (A : I → PolyField n) (p : JetRing n)

def word : List I → JetRing n
  | [] => p
  | i :: v => lieDerivative (A i) (word v)

theorem word_degree {B : ℕ} (hp : p.totalDegree ≤ B) (hA : ∀ i j, (A i j).totalDegree ≤ B)
    (v : List I) : (word A p v).totalDegree ≤ (v.length + 1)*B := by
  induction v with
  | nil => simpa [word] using hp
  | cons i v ih =>
    rw [word,lieDerivative]
    apply totalDegree_finsetSum_le
    intro j _
    refine (totalDegree_mul _ _).trans ?_
    calc
      _ ≤ B + (v.length+1)*B := Nat.add_le_add (hA i j) ((Precision.totalDegree_pderiv_le _ _).trans ih)
      _ = _ := by rw [List.length_cons]; ring

private def words (k : ℕ) := {q : JetRing n | ∃ v : List I, v.length ≤ k ∧ word A p v = q}
private def W (k : ℕ) := Ideal.span (words A p k)

private theorem monoW : Monotone (W A p) := by
  intro i j hij
  apply Ideal.span_mono
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨v,hv.trans hij,rfl⟩

private theorem stepW (i : I) {k : ℕ} {q : JetRing n} (hq : q ∈ W A p k) :
    fieldDerivation (A i) q ∈ W A p (k+1) := by
  induction hq using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v,hv,rfl⟩ := hx
    exact Ideal.subset_span ⟨i :: v,Nat.succ_le_succ hv,rfl⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact (W A p _).add_mem hx hy
  | smul c x hx ih =>
    rw [smul_eq_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact (W A p _).add_mem ((W A p _).mul_mem_left c ih)
      ((W A p _).mul_mem_right _ (monoW A p (Nat.le_succ k) hx))

private theorem iterW (i : I) {k : ℕ} {q : JetRing n} (hq : q ∈ W A p k) (j : ℕ) :
    ((fieldDerivation (A i))^[j]) q ∈ W A p (k+j) := by
  induction j with
  | zero => simpa using hq
  | succ j ih =>
    rw [Function.iterate_succ_apply',← Nat.add_assoc]
    exact stepW A p i ih

private theorem stableW {k N : ℕ} {P : Ideal (JetRing n)} (hp : P ∈ (W A p k).minimalPrimes)
    (hN : ∀ q ∈ (W A p k).radical, q^N ∈ W A p k)
    (he : W A p (k+N) ≤ P) (v : List I) : word A p v ∈ P := by
  induction v with
  | nil => exact hp.le (Ideal.subset_span ⟨[],Nat.zero_le _,rfl⟩)
  | cons i v ih =>
    exact stable_minimal_of_derivatives (fieldDerivation (A i)) hp hN
      (fun _ hx => he (iterW A p i hx N)) _ ih

def wordBound (n B : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => let k := wordBound n B i
           k + ((k+1)*B+2)^(4^n)

theorem exists_short_word {B : ℕ} (hp : p.totalDegree ≤ B) (hA : ∀ i j, (A i j).totalDegree ≤ B)
    {x : Fin n → ℂ} (hx : ∃ v, eval x (word A p v) ≠ 0) :
    ∃ v, v.length ≤ wordBound n B (n+1) ∧ eval x (word A p v) ≠ 0 := by
  let m : Spec n := PrimeSpectrum.comap (eval x) ⟨⊥,inferInstance⟩
  have he (q : JetRing n) : q ∈ m.asIdeal ↔ eval x q = 0 := Iff.rfl
  let T := wordBound n B
  obtain ⟨v,hv⟩ := hx
  have hh (i : ℕ) : ∀ P : Spec n, P ≤ m → W A p (T i) ≤ P.asIdeal → (i : ℕ∞) ≤ Order.height P := by
    induction i with
    | zero => simp
    | succ i ih =>
      intro P hP hJ
      let N := ((T i+1)*B+2)^(4^n)
      change W A p (T i+N) ≤ P.asIdeal at hJ
      have hpow (q) (hq : q ∈ (W A p (T i)).radical) : q^N ∈ W A p (T i) := by
        apply pow_mem_span_of_mem_radical _ hq
        rintro _ ⟨w,hw,rfl⟩
        exact (word_degree A p hp hA w).trans (Nat.mul_le_mul_right _ (by omega))
      obtain ⟨Q,hQ,hle⟩ := Ideal.exists_minimalPrimes_le ((monoW A p (Nat.le_add_right ..)).trans hJ)
      let P' : Spec n := ⟨Q,hQ.isPrime⟩
      have hlt : P' < P := by
        refine lt_of_le_of_ne hle (fun heq => ?_)
        have hl : W A p (T i+N) ≤ Q := by
          change W A p (T i+N) ≤ P'.asIdeal
          rwa [heq]
        exact hv ((he _).mp (hP (hle (stableW A p hQ hpow hl v))))
      rw [Nat.cast_add,Nat.cast_one]
      exact (add_le_add_left (ih P' (hlt.le.trans hP) hQ.le) 1).trans (Order.height_add_one_le hlt)
  by_contra! hn
  have hl := hh (n+1) m le_rfl (Ideal.span_le.mpr (by
    rintro _ ⟨w,hw,rfl⟩
    exact (he _).mpr (hn w hw)))
  have hr : Order.height m ≤ (n : ℕ∞) :=
    (le_self_add).trans (height_add_coheight_le m)
  have : n+1 ≤ n := by exact_mod_cast hl.trans hr
  omega

end
end ZilberPink.Separation
