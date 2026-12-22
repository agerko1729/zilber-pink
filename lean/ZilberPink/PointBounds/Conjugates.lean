import ZilberPink.BoundaryCount.Conclusion
import ZilberPink.CMParameterIndex
import ZilberPink.BKUCrossLine
import ZilberPink.KummerConjugates
import ZilberPink.LocalPacketHeight

/-!
# Finiteness from many conjugates with small certificates

The archimedean positions of the samples are unrestricted.
The input is a count of distinct witnesses, with denominators
bounded polynomially in the degree of the parameter.
-/

namespace ZilberPink.ConjugateCount

open Precision Precision.LineApprox
open scoped NumberField
noncomputable section
open Polynomial

variable {K : Type} [Field K] [NumberField K] {p : Polynomial ℚ} {B : ℝ}

/-- For irreducible p all roots in number fields have the same
absolute logarithmic Weil height. -/
def HeightAtMost (p : Polynomial ℚ) (B : ℝ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (x : K),
    (p.map (algebraMap ℚ K)).IsRoot x ∧ absoluteHeight x ≤ B

theorem HeightAtMost.root (h : HeightAtMost p B) (hp : Irreducible p) {x : K}
    (hx : (p.map (algebraMap ℚ K)).IsRoot x) : absoluteHeight x ≤ B := by
  obtain ⟨L,hL,hF,y,hy,h⟩ := h
  letI := hL
  letI := hF
  exact (LocalPacket.height_eq hp _ _ hx hy).le.trans h

def conjugates (p : Polynomial ℚ) : Finset ℂ := (p.map (algebraMap ℚ ℂ)).roots.toFinset

theorem card_conjugates (hp : Irreducible p) : (conjugates p).card = p.natDegree := by
  rw [conjugates,Multiset.toFinset_card_of_nodup (nodup_roots hp.separable.map),
    ←(IsAlgClosed.splits _).natDegree_eq_card_roots,natDegree_map]

theorem HeightAtMost.mono {H H' : ℝ} (h : HeightAtMost p H) (hb : H ≤ H') :
    HeightAtMost p H' := by
  obtain ⟨K,hK,hN,x,hx,hh⟩ := h
  exact ⟨K,hK,hN,x,hx,hh.trans hb⟩

end

/-!
## Conjugates fixing finitely many complex constants

Even when fixed elliptic invariants are transcendental, one can
preserve them and still retain a fixed fraction of the conjugates
of every algebraic parameter. Hold fixed the finitely many
algebraic coefficients cutting out their joint relation ideal.
-/

noncomputable section

open Set MvPolynomial

private theorem parameters {n : ℕ} (a : Fin n → ℂ) :
    ∃ D : Finset ℂ, (∀ d ∈ D, IsAlgebraic ℚ d) ∧
      ∀ σ : ℂ ≃+* ℂ, (∀ d ∈ D, σ d = d) →
        ∃ τ : ArithmeticAut, τ ∘ σ ∘ a = a := by
  classical
  let S := {p : MvPolynomial (Fin n) ℂ | (∀ i, IsAlgebraic ℚ (p.coeff i)) ∧ eval a p = 0}
  obtain ⟨T,hT,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).mp
    (IsNoetherian.noetherian (Ideal.span S))
  let D := T.biUnion fun p => p.support.image p.coeff
  refine ⟨D,?_,?_⟩
  · intro d hd
    obtain ⟨p,hp,h⟩ := Finset.mem_biUnion.mp hd
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact (hT hp).1 i
  have hh (σ : ℂ ≃+* ℂ) (hs : ∀ d ∈ D, σ d = d) :
      ∀ p ∈ S, eval (σ ∘ a) p = 0 := by
    have h : Ideal.span S ≤ RingHom.ker (eval (σ ∘ a)) := by
      change Submodule.span _ S ≤ _
      rw [he]
      apply Submodule.span_le.mpr
      intro p hp
      change eval (σ ∘ a) p = 0
      have hσ : p.map σ.toRingHom = p := by
        ext i
        rw [coeff_map]
        by_cases hi : i ∈ p.support
        · exact hs _ (Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩)
        rw [notMem_support_iff.mp hi,map_zero]
      have hu := MvPolynomial.map_eval σ.toRingHom a p
      rw [hσ,(hT hp).2,map_zero] at hu
      exact hu.symm
    exact fun _ hp => h (Submodule.subset_span hp)
  intro σ hσ
  have ht : ∀ d ∈ D, σ.symm d = d := fun d hd => σ.injective (by rw [σ.apply_symm_apply,hσ d hd])
  let K := algebraicClosure ℚ ℂ
  have ha (p : MvPolynomial (Fin n) K) (i) :
      IsAlgebraic ℚ ((p.map (algebraMap K ℂ)).coeff i) := by
    rw [coeff_map]
    exact mem_algebraicClosure_iff.mp (p.coeff i).property
  apply Specialization.exists_arithmeticAut
  · intro p hp
    rw [eval₂_eq_eval_map] at hp ⊢
    let q := p.map (algebraMap K ℂ)
    have h : q.map σ.symm.toRingHom ∈ S := by
      refine ⟨fun i => ?_,?_⟩
      · rw [coeff_map]
        exact IsAlgebraic.algHom σ.symm.toRingHom.toRatAlgHom (ha p i)
      rw [RationalEquations.eval_comp_aut σ a] at hp
      exact σ.injective (hp.trans (map_zero σ).symm)
    have hg := hh σ.symm ht _ h
    have hu := MvPolynomial.map_eval σ.symm.toRingHom a q
    exact σ.symm.injective (hu.trans (hg.trans (map_zero _).symm))
  intro p hp
  rw [eval₂_eq_eval_map] at hp ⊢
  exact hh σ hσ _ ⟨ha p,hp⟩

/-- The finite set of representatives is independent of the
algebraic point. The correction fixes every algebraic number. -/
theorem finite_representatives (S : Finset ℂ) :
    ∃ T : Finset (ℂ ≃+* ℂ), ∀ σ : ℂ ≃+* ℂ, ∃ ρ ∈ T, ∃ ν : ℂ ≃+* ℂ,
      (∀ a ∈ S, ν a = a) ∧ ∀ z : ℂ, IsAlgebraic ℚ z → σ z = ρ (ν z) := by
  classical
  let e := Fintype.equivFin S
  let a := Subtype.val ∘ e.symm
  obtain ⟨D,hD,hd⟩ := parameters a
  let f := fun σ : ℂ ≃+* ℂ => fun x : D => σ x.val
  have h : (range f).Finite := by
    apply (Set.Finite.pi' (fun x : D => Legendre.finite_conjugates (hD x.val x.property))).subset
    rintro _ ⟨σ,rfl⟩ x
    exact ⟨σ,rfl⟩
  letI := h.fintype
  choose g hg using fun y : range f => y.property
  refine ⟨Finset.univ.image g,fun σ => ?_⟩
  let i : range f := ⟨f σ,mem_range_self _⟩
  let ρ := g i
  let η := σ.trans ρ.symm
  have he (z : ℂ) (hz : z ∈ D) : η z = z := by
    have h' : ρ z = σ z := congrFun (hg i) ⟨z,hz⟩
    change ρ.symm (σ z) = z
    rw [←h',ρ.symm_apply_apply]
  obtain ⟨τ,hτ⟩ := hd η he
  refine ⟨ρ,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,η.trans τ.toRingEquiv,?_,?_⟩
  · intro z hz
    have h' := congrFun hτ (e ⟨z,hz⟩)
    simpa [a] using h'
  intro z hz
  change σ z = ρ (τ (η z))
  have hz' : IsAlgebraic ℚ (η z) := IsAlgebraic.algHom η.toRingHom.toRatAlgHom hz
  rw [τ.fix hz']
  exact (ρ.apply_symm_apply _).symm

end

/-!
## Conjugate points on a punctured line
-/

noncomputable section

open Set Polynomial Coordinates.AffineLine

variable {p : Polynomial ℚ} {F : Finset ℂ} {z : ℂ}

theorem mem_conjugates_iff (hp : Irreducible p) :
    z ∈ conjugates p ↔ aeval z p = 0 := by
  rw [conjugates,Multiset.mem_toFinset,mem_roots (Polynomial.map_ne_zero hp.ne_zero),
    IsRoot,eval_map,aeval_def]

private theorem exists_aut (hp : Irreducible p) {w : ℂ}
    (hz : aeval z p = 0) (hw : aeval w p = 0) :
    ∃ σ : ℂ ≃+* ℂ, σ z = w := by
  letI : Fact (Irreducible p) := ⟨hp⟩
  obtain ⟨σ,hσ⟩ := Precision.LineApprox.aut_embeddings
    (AdjoinRoot.lift (algebraMap ℚ ℂ) z hz) (AdjoinRoot.lift (algebraMap ℚ ℂ) w hw)
  exact ⟨σ,by simpa only [AdjoinRoot.lift_root] using hσ (AdjoinRoot.root p)⟩

/-- A fixed positive fraction of the roots can be reached by
automorphisms preserving all prescribed constants and punctures. -/
theorem fixed_packet (F S : Finset ℂ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (p : Polynomial ℚ), Irreducible p → ∀ x : Space F,
      coord x ∈ conjugates p → ∃ E : Finset (Space F), δ*(p.natDegree:ℝ) ≤ E.card ∧
        ∀ y ∈ E, coord y ∈ conjugates p ∧ ∃ σ : ℂ ≃+* ℂ,
          (∀ a ∈ S, σ a = a) ∧ σ (coord x) = coord y := by
  classical
  obtain ⟨T,hT⟩ := finite_representatives (F ∪ S)
  have hp' : 0 < (T.card:ℝ) + 1 := by positivity
  refine ⟨((T.card:ℝ)+1)⁻¹,inv_pos.mpr hp',fun p hp x hx => ?_⟩
  let U := {y : Space F | coord y ∈ conjugates p ∧ ∃ σ : ℂ ≃+* ℂ,
    (∀ a ∈ S, σ a = a) ∧ σ (coord x) = coord y}
  have hU : U.Finite := ((conjugates p).finite_toSet.preimage coord_injective.injOn).subset
    (fun _ hy => hy.1)
  let E := hU.toFinset
  have hx' := (mem_conjugates_iff hp).mp hx
  let A := fun ρ : ℂ ≃+* ℂ => E.image (fun y => ρ (coord y))
  have hc : conjugates p ⊆ T.biUnion A := by
    intro w hw
    obtain ⟨σ,he⟩ := exists_aut hp hx' ((mem_conjugates_iff hp).mp hw)
    obtain ⟨ρ,hρ,ν,hν,h⟩ := hT σ
    have hn : ν (coord x) ∉ F := by
      intro hz
      have hh := ν.injective (hν _ (Finset.mem_union_left S hz))
      exact coord_notMem x (hh ▸ hz)
    let y := Coordinates.AffineLine.of (ν (coord x)) hn
    have hy : y ∈ E := by
      apply hU.mem_toFinset.mpr
      refine ⟨(mem_conjugates_iff hp).mpr ?_,ν,fun a ha => hν a (Finset.mem_union_right F ha),rfl⟩
      exact (aeval_algHom_apply ν.toRingHom.toRatAlgHom _ p).trans (by rw [hx',map_zero])
    exact Finset.mem_biUnion.mpr ⟨ρ,hρ,Finset.mem_image.mpr
      ⟨y,hy,(h _ ⟨p,hp.ne_zero,hx'⟩).symm.trans he⟩⟩
  have hd : p.natDegree ≤ T.card * E.card := calc
    p.natDegree = (conjugates p).card := (card_conjugates hp).symm
    _ ≤ (T.biUnion A).card := Finset.card_le_card hc
    _ ≤ ∑ ρ ∈ T, (A ρ).card := Finset.card_biUnion_le
    _ ≤ ∑ _ρ ∈ T, E.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = _ := by simp
  refine ⟨E,?_,fun _ hy => hU.mem_toFinset.mp hy⟩
  rw [inv_mul_le_iff₀ hp']
  have hh : (p.natDegree:ℝ) ≤ (T.card:ℝ) * E.card := by exact_mod_cast hd
  linarith only [hh,Nat.cast_nonneg (α:=ℝ) E.card]

end

end ZilberPink.ConjugateCount

namespace ZilberPink.ConjugateCount
open Coordinates Real Polynomial
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

/-- The constant is uniform over the size parameter and the sample.
Only distinctness, number and projector cost of the samples matter. -/
theorem bound_samples (h : V.SubpowerCount) (A δ : ℝ) (k : ℕ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ (n : ℕ) (E : Finset B.X), δ*n ≤ E.card →
      (∀ y ∈ E, V.highOrbitLoss y ∧ (V.lossCost y:ℝ) ≤ A*(n:ℝ)^k) → n ≤ N := by
  let ε := 1/(2*((k:ℝ)+1))
  obtain ⟨C,hC,hc⟩ := h ε (by unfold ε;positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt (max (max 1 A) ((C/δ)^2))
  refine ⟨N,?_⟩
  intro n E he hE
  by_contra! hn
  let d : ℝ := n
  have hh : max (max 1 A) ((C/δ)^2) < d := hN.trans (Nat.cast_lt.mpr hn)
  simp only [max_lt_iff] at hh
  have hd : 0 < d := zero_lt_one.trans hh.1.1
  let H := d^(k+1)
  obtain ⟨hf,hc'⟩ := hc H (one_le_pow₀ hh.1.1.le)
  have hu : (E : Set B.X) ⊆ {y | V.highOrbitLoss y ∧ (V.lossCost y:ℝ) ≤ H} := by
    intro y hy
    obtain ⟨hp,hb⟩ := hE y hy
    refine ⟨hp,hb.trans ?_⟩
    rw [show H = d*d^k from pow_succ' ..]
    exact mul_le_mul_of_nonneg_right hh.1.2.le (by positivity)
  have hv := Set.ncard_le_ncard hu hf
  rw [Set.ncard_coe_finset] at hv
  have hg : H^ε = sqrt d := by
    unfold H
    rw [←rpow_natCast_mul hd.le,sqrt_eq_rpow]
    congr 1
    unfold ε
    push_cast;field_simp
  have hg' : δ*d ≤ C*sqrt d := by
    rw [←hg]
    exact he.trans ((Nat.cast_le.mpr hv).trans hc')
  have hb : sqrt d ≤ C/δ := by
    rw [le_div_iff₀ hδ]
    apply le_of_mul_le_mul_right _ (sqrt_pos.mpr hd)
    rw [show sqrt d * δ * sqrt d = δ*d by rw [mul_comm (sqrt d),mul_assoc,mul_self_sqrt hd.le]]
    linarith only [hg']
  exact hh.2.not_ge ((sq_sqrt hd.le).ge.trans (pow_le_pow_left₀ (sqrt_nonneg d) hb 2))

/-- Enough distinct points with small certificates suffice for
finiteness. This does not assert that these sets exist. -/
theorem finiteOptima_of_samples (hd : sdim (whole B.X) ≤ 1) (A k : ℕ)
    (h : ∀ x, V.highOrbitLoss x → ∃ E : Finset B.X, x ∈ E ∧
      ∀ y ∈ E, V.highOrbitLoss y ∧ V.lossCost y ≤ A*E.card^k) : V.FiniteOptima := by
  obtain ⟨N,hN⟩ := bound_samples V (V.subpower_cost hd) A 1 k zero_lt_one
  apply V.finiteOptima_of_whole_curve B.smooth hd
  rw [show inside (Set.univ : Set B.X) = Set.univ by ext; simp [inside]]
  apply (V.exceptionalPoints_iff_optima_curve B.smooth hd).mp
  apply (V.finite_curve_certificates hd (A*N^k)).subset
  intro x hx
  have hl : V.highOrbitLoss x := by
    rw [Variation.highOrbitLoss,V.domain_point]
    exact hx
  obtain ⟨E,he,hE⟩ := h x hl
  have hc : E.card ≤ N := hN E.card E (by simp) (fun y hy =>
    ⟨(hE y hy).1,by exact_mod_cast (hE y hy).2⟩)
  exact (V.lossCost_spec hl).mono ((hE x he).2.trans (by gcongr)) (by omega)

/-- If enough points above conjugate parameters have small
certificates, only finitely many parameters qualify. No bound on
Weil height is required. The function f is arbitrary. -/
theorem finite_packets_global (hd : sdim (whole B.X) ≤ 1) (f : B.X → ℂ) (A δ : ℝ) (k : ℕ) (hδ : 0 < δ) :
    {x : ℂ | ∃ p : Polynomial ℚ, Irreducible p ∧ x ∈ conjugates p ∧
      ∃ E : Finset B.X, δ*(p.natDegree:ℝ) ≤ E.card ∧
        ∀ y ∈ E, f y ∈ conjugates p ∧ V.highOrbitLoss y ∧
          (V.lossCost y:ℝ) ≤ A*(p.natDegree:ℝ)^k}.Finite := by
  obtain ⟨N,hN⟩ := bound_samples V (V.subpower_cost hd) A δ k hδ
  obtain ⟨C,hC,hb⟩ := V.subpower_cost hd 1 zero_lt_one
  let a := max 1 (max 0 A * (N:ℝ)^k)
  let S := {y | (V.highOrbitLoss y ∧ (V.lossCost y:ℝ) ≤ a) ∧ IsAlgebraic ℚ (f y)}
  have hs : S.Finite := (hb _ (le_max_left ..)).1.subset fun _ hy => hy.1
  apply (hs.biUnion (fun y hy => Legendre.finite_conjugates hy.2)).subset
  rintro x ⟨p,hp,hx,E,he,hE⟩
  have hn := hN p.natDegree E he (fun y hy => (hE y hy).2)
  have h₁ : (0:ℝ) < p.natDegree := by exact_mod_cast hp.natDegree_pos
  have h₂ : 0 < E.card := by exact_mod_cast (mul_pos hδ h₁).trans_le he
  obtain ⟨y,hy⟩ := Finset.card_pos.mp h₂
  obtain ⟨h₃,hl,ht⟩ := hE y hy
  have h₄ := (mem_conjugates_iff hp).mp h₃
  obtain ⟨σ,hσ⟩ := exists_aut hp h₄ ((mem_conjugates_iff hp).mp hx)
  refine Set.mem_iUnion₂.mpr ⟨y,⟨⟨hl,ht.trans ?_⟩,p,hp.ne_zero,h₄⟩,σ,hσ⟩
  apply le_trans _ (le_max_right _ _)
  exact mul_le_mul (le_max_right ..) (pow_le_pow_left₀ h₁.le (Nat.cast_le.mpr hn) k)
    (by positivity) (le_max_left ..)

/-- No field of definition for the variation is required.
Each point may have a different rational grading certificate. -/
theorem finite_certificate_packets_global (hd : sdim (whole B.X) ≤ 1)
    (f : B.X → ℂ) (A δ : ℝ) (k : ℕ) (hδ : 0 < δ) :
    {x : ℂ | ∃ p : Polynomial ℚ, Irreducible p ∧ x ∈ conjugates p ∧
      ∃ E : Finset B.X, δ*(p.natDegree:ℝ) ≤ E.card ∧
        ∀ y ∈ E, f y ∈ conjugates p ∧ ∃ n : ℕ, (n:ℝ) ≤ A*(p.natDegree:ℝ)^k ∧
          GradingProjector.Cert V y n (V.data.a (whole B.X)-2)}.Finite := by
  apply (finite_packets_global V hd f A δ k hδ).subset
  rintro x ⟨p,hp,hx,E,he,hE⟩
  refine ⟨p,hp,hx,E,he,fun y hy => ?_⟩
  obtain ⟨hc,n,hn,ht⟩ := hE y hy
  obtain ⟨hl,hb⟩ := (V.cert_iff_lossCost y n).mp ht
  exact ⟨hc,hl,(Nat.cast_le.mpr hb).trans hn⟩

end
end ZilberPink.ConjugateCount
