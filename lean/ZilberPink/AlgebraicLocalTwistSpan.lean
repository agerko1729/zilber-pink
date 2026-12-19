import ZilberPink.AlgebraicLocalHeight

/-!
# Finiteness after perturbing high powers of a normalization

Express multiplication by each perturbation on a finite set of
module generators. A power exceeding all those coefficient degrees
reduces any monomial outside a finite box to ones of lower degree.
-/

namespace ZilberPink.PrimeChart

open MvPolynomial Set
noncomputable section

variable {d k : ℕ} {B : Type} [CommRing B] [Algebra ℂ B]

def SpansOver (f : Pol d →ₐ[ℂ] B) (v : Fin k → B) : Prop :=
  ∀ b : B, ∃ p : Fin k → Pol d, ∑ j, f (p j) * v j = b

theorem spansOver_of_integral [Algebra.FiniteType ℂ B] (f : Pol d →ₐ[ℂ] B)
    (hf : f.IsIntegral) : ∃ (k : ℕ) (v : Fin k → B), SpansOver f v := by
  algebraize [f.toRingHom]
  letI := Algebra.FiniteType.of_restrictScalars_finiteType ℂ (Pol d) B
  letI : Algebra.IsIntegral (Pol d) B := ⟨hf⟩
  letI : Module.Finite (Pol d) B := Algebra.IsIntegral.finite
  obtain ⟨k,v,hv⟩ := Module.Finite.exists_fin (R := Pol d) (M := B)
  refine ⟨k,v,fun b => ?_⟩
  obtain ⟨p,hp⟩ := (Submodule.mem_span_range_iff_exists_fun (Pol d)).mp
    (show b ∈ Submodule.span (Pol d) (range v) by rw [hv]; trivial)
  simp only [Algebra.smul_def] at hp
  exact ⟨p,hp⟩

variable {f : Pol d →ₐ[ℂ] B} {v : Fin k → B}

theorem SpansOver.center (h : SpansOver f v) (c : Fin d → ℂ) :
    SpansOver (aeval (fun i => f (X i) - algebraMap ℂ B (c i))) v := by
  let g : Pol d →ₐ[ℂ] B := aeval (fun i => f (X i) - algebraMap ℂ B (c i))
  let b := bind₁ (fun i => X i + C (c i))
  have he : g.comp b = f := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [b,g]
  intro x
  obtain ⟨p,hp⟩ := h x
  exact ⟨b ∘ p,show ∑ j, (g.comp b) (p j) * v j = x by rw [he,hp]⟩

private theorem poly_mem [Algebra (Pol d) B] [IsScalarTower ℂ (Pol d) B]
    (S : Submodule (Pol d) B) (b : B) (p : Pol d)
    (h : ∀ e : Fin d →₀ ℕ, e.degree ≤ p.totalDegree → f (monomial e 1) * b ∈ S) :
    f p * b ∈ S := by
  rw [p.as_sum,map_sum,Finset.sum_mul]
  refine S.sum_mem fun e he => ?_
  have hh := (S.restrictScalars ℂ).smul_mem (p.coeff e) (h e (le_totalDegree he))
  rw [Algebra.smul_def,← f.commutes,← mul_assoc,← map_mul,algebraMap_eq,C_mul_monomial,mul_one] at hh
  exact hh

theorem SpansOver.high_powers (h : SpansOver f v) (L : Fin d → B) :
    ∃ N : ℕ, 2 ≤ N ∧ (aeval (fun i => f (X i)^N + L i) : Pol d →ₐ[ℂ] B).IsIntegral := by
  classical
  choose p hp using fun i j => h (L i * v j)
  obtain ⟨D,hD⟩ := (finite_range (fun z : Fin d × Fin k × Fin k =>
    (p z.1 z.2.1 z.2.2).totalDegree)).bddAbove
  let N := D + 2
  let g : Pol d →ₐ[ℂ] B := aeval (fun i => f (X i)^N + L i)
  algebraize [g.toRingHom]
  let A := {e : Fin d →₀ ℕ // ∀ i, e i < N}
  letI : Finite A := Finite.of_injective (fun e : A => fun i => (⟨e.val i,e.property i⟩ : Fin N))
    (fun _ _ he => Subtype.ext (Finsupp.ext (fun i => congrArg Fin.val (congrFun he i))))
  let w := fun z : A × Fin k => f (monomial z.1.val 1) * v z.2
  let S := Submodule.span (Pol d) (range w)
  have hm (m : ℕ) (e : Fin d →₀ ℕ) (he : e.degree = m) (j : Fin k) :
      f (monomial e 1) * v j ∈ S := by
    induction m using Nat.strong_induction_on generalizing e j with
    | h m ih =>
      by_cases hb : ∀ i, e i < N
      · exact Submodule.subset_span ⟨(⟨e,hb⟩,j),rfl⟩
      push Not at hb
      obtain ⟨i,hi⟩ := hb
      let a := e - Finsupp.single i N
      have hd : e = Finsupp.single i N + a :=
        (add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr hi)).symm
      rw [hd,map_add,Finsupp.degree_single] at he
      have hb := ih a.degree (by omega) a rfl j
      have h₁ := S.smul_mem (X i) hb
      rw [Algebra.smul_def] at h₁
      change g (X i) * (f (monomial a 1) * v j) ∈ S at h₁
      have h₂ : f (monomial a 1) * (L i * v j) ∈ S := by
        rw [← hp i j,Finset.mul_sum]
        apply S.sum_mem
        intro l _
        rw [← mul_assoc,← map_mul]
        apply poly_mem
        intro b hh
        have hl : (p i j l).totalDegree ≤ D := hD ⟨(i,j,l),rfl⟩
        have ht : (monomial a (1 : ℂ) * p i j l).totalDegree ≤ a.degree + D :=
          (totalDegree_mul _ _).trans (add_le_add (totalDegree_monomial_le _ _) hl)
        exact ih b.degree (by omega) b rfl l
      rw [hd,monomial_single_add,map_mul,map_pow]
      have hh : g (X i) = f (X i)^N + L i := aeval_X _ _
      rw [hh] at h₁
      convert S.sub_mem h₁ h₂ using 1
      ring
  have hs : S = ⊤ := by
    apply top_unique
    intro b _
    obtain ⟨q,rfl⟩ := h b
    exact S.sum_mem fun j _ => poly_mem S _ _ (fun e _ => hm _ e rfl j)
  letI : Module.Finite (Pol d) B := ⟨hs ▸ Submodule.fg_span (finite_range w)⟩
  exact ⟨N,by omega,fun b => IsIntegral.of_finite (Pol d) b⟩

end
end ZilberPink.PrimeChart
