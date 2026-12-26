import ZilberPink.TraceCorrespondence.Uniform
import ZilberPink.TraceCorrespondence.PairedLoops
import ZilberPink.GaloisMarkCharacter

/-!
# Stability at a complex mark
-/

namespace ZilberPink.RiemannCover
open PathCover
noncomputable section

private theorem exists_restriction (σ : ℂ ≃+* ℂ) : ∃ g : GalQ, Extends σ g := by
  letI : IsAlgClosure ℚ Kbar := algebraicClosure.isAlgClosure ℚ ℂ
  let e : ℂ ≃ₐ[ℚ] ℂ := AlgEquiv.ofRingEquiv (f:=σ) σ.toRingHom.toRatAlgHom.commutes
  exact ⟨e.restrictNormal Kbar,fun c => (e.restrictNormal_commutes Kbar c).symm⟩

theorem Stable.fixed_numbers {P : Finset ℂ} {x : punctured P} {T : Type} {ψ : Completed x → T}
    (h : Stable ψ) : ∃ s : Finset ℂ, ∀ σ : baseAut x, (∀ t ∈ s, σ.val t = t) →
      ∀ a, ψ (profiniteAction x σ a) = ψ a := by
  classical
  haveI : IsAlgClosure ℚ Kbar := algebraicClosure.isAlgClosure ℚ ℂ
  haveI : IsGalois ℚ Kbar := ⟨⟩
  obtain ⟨E,hE,_,he⟩ := (krullTopology_mem_nhds_one_iff_of_normal ℚ Kbar _).mp h
  haveI := hE
  let b := Module.finBasis ℚ E
  refine ⟨Finset.univ.image (fun i => (b i).val.val),fun σ hs => ?_⟩
  obtain ⟨g,hg⟩ := exists_restriction σ.val
  refine he ?_ σ hg
  let e := E.val.toLinearMap
  have heq : g.toLinearEquiv.toLinearMap.comp e = e := by
    apply b.ext
    intro i
    apply Subtype.ext
    exact (hg (b i).val).symm.trans (hs _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  exact fun t => DFunLike.congr_fun heq t

end
end ZilberPink.RiemannCover

namespace ZilberPink.RiemannCover
open PathCover Set Filter Coordinates AffineLine Arithmetic Trace
noncomputable section

variable {P Q : Finset ℂ} {x : punctured P} {y : punctured Q} {r : ℕ}

private theorem paired_fixed (V : Variation (model P) r) (q : MvPolynomial (Fin 2) ℂ)
    {n k : ℕ} {ψ : Completed y → ℚ_[2]}
    (hc : Continuous ψ) (hp : ∀ g : Loops x, ∃ w : Loops y, Paired q (g^n) w)
    (ht : ∀ (g : Loops x) (w : Loops y), Paired q g w → character V x (eta _ g ^ k) = ψ (eta _ w))
    (σ : baseAut x) (τ : baseAut y) (he : σ.val = τ.val) (hf : q.map σ.val.toRingHom = q)
    (hs : ∀ a, ψ (profiniteAction y τ a) = ψ a) (a : Completed x) :
    character V x (profiniteAction x σ a ^ (n*k)) = character V x (a ^ (n*k)) := by
  have hclosed : ClosedPairs q x y ⊆ {z | character V x (z.1 ^ k) = ψ z.2} := by
    refine closure_minimal ?_ (isClosed_eq ((continuous_character V x).comp (continuous_fst.pow k))
      (hc.comp continuous_snd))
    rintro _ ⟨g,w,h,rfl⟩
    exact ht g w h
  have hχ := (continuous_character V x).comp (continuous_pow (n*k))
  refine completed_ext (hχ.comp (continuous_profiniteAction x σ)) hχ ?_ a
  intro g
  obtain ⟨w,hw⟩ := hp g
  have h : (eta _ (g^n),eta _ w) ∈ ClosedPairs q x y := subset_closure ⟨g^n,w,hw,rfl⟩
  have h' := hclosed (paired_invariant q σ τ he hf h)
  change character V x (profiniteAction x σ (eta _ (g^n)) ^ k) = ψ (profiniteAction y τ (eta _ w)) at h'
  rw [hs,←ht _ _ hw,map_pow,map_pow,←pow_mul,←pow_mul] at h'
  exact h'

private theorem fixed_poly {σ : ℂ ≃+* ℂ} {q : MvPolynomial (Fin 2) ℂ}
    (h : ∀ t ∈ q.coeffs, σ t = t) : q.map σ.toRingHom = q := by
  ext m
  rw [MvPolynomial.coeff_map]
  by_cases hz : q.coeff m = 0
  · rw [hz,map_zero]
  exact h _ (MvPolynomial.coeff_mem_coeffs m hz)

private theorem complex_power (V : Variation (model P) r) (z : Space P) {m : ℕ} (hm : 0 < m)
    (h : (traceOrbit (profiniteAction (planePoint z)) (fun a => character V (planePoint z) (a^m))).Finite) :
    (traceOrbit (complexAction z) (matrixTrace (V.dyadicPi z))).Finite := by
  apply (V.finite_dyadic_iff_power (smooth P) (continuous_complexAction z) hm).mpr
  apply Submodule.fg_span
  let e := planeEquiv z
  refine (h.image (fun u => u ∘ e)).subset ?_
  rintro _ ⟨σ,rfl⟩
  refine ⟨_,mem_range_self σ,funext fun a => ?_⟩
  change matrixTrace (V.dyadicPi z) (e.symm (profiniteAction _ σ (e a)^m)) =
    matrixTrace (V.dyadicPi z) (e.symm (profiniteAction _ σ (e a))^m)
  rw [map_pow]

/-- An identity on paired loops passes to the whole dyadic orbit.
The first power ensures a partner exists. The second power is the
one used in the trace identity. -/
theorem complex_of_pairs (V : Variation (model P) r) (z : Space P)
    (q : MvPolynomial (Fin 2) ℂ) {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    {ψ : Completed y → ℚ_[2]} (hc : Continuous ψ) (s : Finset ℂ)
    (hfix : ∀ τ : baseAut y, (∀ c ∈ s, τ.val c = c) → ∀ a, ψ (profiniteAction y τ a) = ψ a)
    (hu : ∀ g : Loops x, ∃ w : Loops y, Paired q (g^n) w)
    (ht : ∀ (g : Loops x) (w : Loops y), Paired q g w → character V x (eta _ g ^ k) = ψ (eta _ w)) :
    (traceOrbit (complexAction z) (matrixTrace (V.dyadicPi z))).Finite := by
  letI := pathConnected_punctured P
  let γ := PathConnectedSpace.somePath x (planePoint z)
  apply complex_power V z (Nat.mul_pos hn hk)
  apply finite_of_parameters (planePoint z) _ ((insert x.val P ∪ insert y.val Q) ∪ (s ∪ q.coeffs))
  intro ρ hρ a
  let σ : baseAut x := ⟨ρ.val,baseAut_of_fixing fun _ h => hρ _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))⟩
  let τ : baseAut y := ⟨ρ.val,baseAut_of_fixing fun _ h => hρ _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))⟩
  have hf := hfix τ (fun _ h => hρ _ (Finset.mem_union_right _ (Finset.mem_union_left _ h)))
  have hq : q.map σ.val.toRingHom = q := fixed_poly fun _ h =>
    hρ _ (Finset.mem_union_right _ (Finset.mem_union_right _ h))
  obtain ⟨u,hγ⟩ := profiniteAction_change γ σ ρ rfl
  obtain ⟨b,rfl⟩ := changeCompleted_surjective γ a
  rw [←map_pow,←map_pow,hγ,character_conj,character_change,character_change,map_pow]
  exact paired_fixed V q hc hu ht σ τ rfl hq hf b

end
end ZilberPink.RiemannCover
