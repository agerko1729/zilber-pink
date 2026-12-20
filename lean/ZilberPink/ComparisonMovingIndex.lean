import ZilberPink.ComparisonMovingEstimate
import ZilberPink.ComparisonMovingLarge

/-!
# Polynomial bounds for a varying Hecke correspondence

In an arithmetic subvariety the generic pair may have
transcendental invariants even when neither function descends
over the algebraic numbers.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates Set Filter CM MvPolynomial
open scoped Topology
noncomputable section

theorem match_of_test {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im)
    (hr : Factors.Related z w) (ht : ¬ IsAlgebraic ℚ (Delta.J z + 768) ∨ ¬ IsAlgebraic ℚ (Delta.J w + 768))
    {p : MvPolynomial (Fin 2) ℂ} {b : ℕ} (hp : p ∈ Precision.tests (Fin 2) b) (hn : p ≠ 0)
    (he : eval ![Delta.J z + 768,Delta.J w + 768] p = 0) : BoundedMatch z w b := by
  obtain ⟨u,hu,hu',hu''⟩ := exists_jInvariant (Delta.J z + 768)
  obtain ⟨v,hv,hv',hv''⟩ := exists_jInvariant (Delta.J w + 768)
  have hu₀ : u ∉ twice := by simp [twice,hu,hu']
  have hv₀ : v ∉ twice := by simp [twice,hv,hv']
  obtain ⟨_,k,hk,_,h⟩ := exists_boundedMatch hz hw hr
  have hc := (correspondence_iff_matches hk hz hw).mpr h
  rw [← hu'',← hv''] at hc ht he
  obtain ⟨hm,hh⟩ := matchIndex_spec hu₀ hv₀ ((periodMatch_iff_correspondence hu₀ hv₀).mpr ⟨k,hk,hc⟩)
  rw [hu'',hv''] at hh
  refine ⟨_,hm,?_,(correspondence_iff_matches hm hz hw).mp hh⟩
  have ht' := ht.imp (fun h => mt invariant_algebraic h) (fun h => mt invariant_algebraic h)
  exact ((matchIndex_le_degree ht' hn ((Precision.exists_test_iff p).mp ⟨_,hp⟩) he).trans
    (p.degreeOf_le_totalDegree 1)).trans (Precision.totalDegree_le_of_test hp)

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ}
    {M : ProjectiveModel X n} (A B : UpperCharts M)

theorem polynomial_match (hs : M.Smooth) (hM : M.StableOverAlgebraics) :
    ∃ N : ℕ, ∀ {Z : Subvariety X} {x : X}, Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
      x ∈ (Z : Set X) → (Z : Set X) ⊆ M.arithmeticClosure {x} →
      (¬ IsAlgebraic ℚ (A.jValue x) ∨ ¬ IsAlgebraic ℚ (B.jValue x)) →
      (∃ k, 0 < k ∧ (Z : Set X) ⊆ Corresponds A B k) →
        BoundedMatch (A.value x x) (B.value x x) ((2+M.chartCost Z)^N) := by
  let F := fun x => ![A.jValue x,B.jValue x]
  obtain ⟨a,ha⟩ := bounded_or_arithmetic_part A B hs hM
  obtain ⟨hf,hc⟩ := pair_graphs A B hs
  obtain ⟨d,hd⟩ := hM.partial_image_equation (f:=F) hf hc
  refine ⟨max a d,?_⟩
  rintro Z x hZ hx hg ht ⟨k,hk,hu⟩
  have h₁ (y : X) := A.pos y y (A.covers y)
  have h₂ (y : X) := B.pos y y (B.covers y)
  have hr (y : X) (hy : y ∈ (Z : Set X)) : Factors.Related (A.value y y) (B.value y y) :=
    BoundedMatch.related (h₁ y) (h₂ y) ⟨k,hk,le_rfl,(correspondence_iff_matches hk (h₁ y) (h₂ y)).mp (hu hy)⟩
  rcases ha hZ hx hr with hw | hw
  · exact hw.mono (((le_max_left a d).trans Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (Nat.le_add_right ..) _))
  have hh : F '' (Z : Set X) ∉ 𝓝 (F x) := by
    apply thin_of_correspondence hk _ (F x)
    rintro _ ⟨y,hy,rfl⟩
    exact hu hy
  obtain ⟨p,hp,hn,he⟩ := hd Z x hZ hx hg hh (by intro i; fin_cases i; exact hw.1; exact hw.2)
  exact (match_of_test (h₁ x) (h₂ x) (hr x hx) ht hp hn he).mono
    (Nat.pow_le_pow_right (by omega) (le_max_right ..))

/-- Unless both invariants are algebraic constants, one correspondence
of polynomially bounded index works on the entire subvariety. -/
theorem moving_correspondence (hs : M.Smooth) (hM : M.StableOverAlgebraics) :
    ∃ N : ℕ, ∀ Z : Subvariety X, Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
      (∀ y ∈ (Z : Set X), Factors.Related (A.value y y) (B.value y y)) →
      (¬ ∃ c d : ℂ, IsAlgebraic ℚ c ∧ IsAlgebraic ℚ d ∧ ∀ y ∈ (Z : Set X), A.jValue y = c ∧ B.jValue y = d) →
        ∃ k, 0 < k ∧ k ≤ (2+M.chartCost Z)^N ∧ (Z : Set X) ⊆ Corresponds A B k := by
  obtain ⟨N,hN⟩ := polynomial_match A B hs hM
  refine ⟨N,fun Z hZ hr hn => ?_⟩
  obtain ⟨x,hx⟩ := exists_valuePattern ![A,B] hs Z
  have ht : ¬ (IsAlgebraic ℚ (A.jValue x) ∧ IsAlgebraic ℚ (B.jValue x)) := fun h =>
    hn ⟨_,_,h.1,h.2,fun y hy => ⟨hx.constant 0 h.1 y hy,hx.constant 1 h.2 y hy⟩⟩
  have ha := A.pos x x (A.covers x)
  have hb := B.pos x x (B.covers x)
  obtain ⟨_,k,hk,_,hm⟩ := exists_boundedMatch ha hb (hr x hx.mem)
  have hh := hx.paired 0 1 k hk ((correspondence_iff_matches hk ha hb).mpr hm)
  obtain ⟨d,hd,hc,he⟩ := hN hZ hx.mem hx.generic (not_and_or.mp ht) ⟨k,hk,hh⟩
  exact ⟨d,hd,hc,hx.paired 0 1 d hd ((correspondence_iff_matches hd ha hb).mpr he)⟩

end
end ZilberPink.Legendre.IsogenyHeight
