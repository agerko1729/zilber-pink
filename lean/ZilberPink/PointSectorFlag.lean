import ZilberPink.SectorJetDefect

/-!
# Testing a polynomial frame at nearby flags

Only entries of the frame need to agree up to a negligible
error. The nearby frame need not extend to a nearby tuple
in all variables of the implicit system.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Precision Separation Tensor MvPolynomial Module
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)


omit [IrreducibleSpace X] in
private theorem mem_system_pullback {I : Type} {r' : ℕ} {w : ℤ} {a : Fin r' → ℤ} {B : Mat r'}
    {Q : Matrix (Fin r') (Fin r') ℚ} {hB : Polarized w a Q B} {d : ℤ} (F : FlagSystem hB d)
    (S : Fin r' × Fin r' → MvPolynomial I ℤ) (p : MvPolynomial I ℂ) :
    p ∈ F.pullback S ↔ ∃ q ∈ F.E, map (Int.castRingHom ℂ) (bind₁ S q) = p := by
  classical
  simp only [FlagSystem.pullback,Finset.mem_image]

namespace SectorJetData

variable {V} {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {Z : ℕ → Subvariety X}
    (E : V.SectorJetData I u g Z) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)


def NearbyReferenceBounds : Prop :=
  ∃ (v : ℕ → ℕ) (Q : ℕ → Matrix (Fin r) (Fin r) ℚ) (B R : ℕ → Mat r)
    (hB : ∀ a, Polarized V.weight V.label (Q a) (B a)), Subpower I v u ∧
    (∀ i j, Negligible I u g (fun a => frameValue E.S (E.x a) i j - R a i j)) ∧
    ∀ᶠ a in (I : Filter ℕ), pointBasisHeight V.weight V.label (B a) ≤ 2^(v a) ∧
      Filtered.rank (parabolicSpace V.label (B a))
        (lieSpace (rational_pointGroup V.weight V.label (B a) (hB a).basis)) ≤ V.data.a (Z a) ∧
      R a ∈ arithmeticFrameClosure (orbitFrames V.label (pointGroup V.weight V.label (B a)) (B a))

theorem nearby_of_reference (h : E.ReferenceBounds) : E.NearbyReferenceBounds := by
  obtain ⟨v,Q,B,hB,hv,h⟩ := h
  refine ⟨v,Q,B,fun a => frameValue E.S (E.x a),hB,hv,?_,h⟩
  intro i j
  simpa only [sub_self] using negligible_zero I u g

omit [IrreducibleSpace X] in
include hu in
theorem moderate_frame (i j : Fin r) : Moderate I u g (fun a => frameValue E.S (E.x a) i j) := by
  have hl : LowHeight I u (fun _ => map (Int.castRingHom ℂ) (E.S (i,j))) := by
    apply lowHeight_const hu.2
    intro e
    rw [coeff_map]
    change IsAlgebraic ℚ (↑((E.S (i,j)).coeff e) : ℂ)
    rw [← map_intCast (algebraMap ℚ ℂ)]
    exact isAlgebraic_algebraMap _
  simpa only [eval_map,frameValue] using hl.moderate_eval hu E.sample.point

include hu in
theorem nearby_flag_germ {Q : ℕ → Matrix (Fin r) (Fin r) ℚ} {B R : ℕ → Mat r}
    {hB : ∀ a, Polarized V.weight V.label (Q a) (B a)}
    (F : ∀ a, FlagSystem (hB a) (V.data.a (Z a)))
    (hF : ∀ (J : Type) (S : Fin r × Fin r → MvPolynomial J ℤ),
      LowHeightList I u (fun a => (F a).pullback S))
    (hc : ∀ i j, Negligible I u g (fun a => frameValue E.S (E.x a) i j - R a i j))
    (h : ∀ᶠ a in (I : Filter ℕ), ∀ p ∈ (F a).E,
      eval₂ (Int.castRingHom ℂ) (fun ij => R a ij.1 ij.2) p = 0) :
    ∀ᶠ a in (I : Filter ℕ), ∀ᶠ t in 𝓝 0, ∀ q ∈ (F a).pullback E.S, eval ((E.N.chart a).c t) q = 0 := by
  classical
  let f := Int.castRingHom ℂ
  let T := (MvPolynomial.X : Fin r × Fin r → MvPolynomial (Fin r × Fin r) ℤ)
  have hh : ∀ᶠ a in (I : Filter ℕ), ∀ q ∈ (F a).pullback E.S,
      ∀ᶠ t in 𝓝 0, eval ((E.N.chart a).c t) q = 0 := by
    apply (hF _ E.S).eventually_all
    intro q hq hmem
    have hp (a) : ∃ p, (p ∈ (F a).E ∨ p = 0) ∧ map f (bind₁ E.S p) = q a := by
      rcases hmem a with ha | ha
      · obtain ⟨p,hp,he⟩ := (mem_system_pullback (F a) E.S (q a)).mp ha
        exact ⟨p,Or.inl hp,he⟩
      exact ⟨0,Or.inr rfl,by rw [map_zero,map_zero,ha]⟩
    choose p hp he using hp
    let t := fun a => map f (bind₁ T (p a))
    have ht : LowHeight I u t := by
      apply hF _ T
      intro a
      rcases hp a with ha | ha
      · exact Or.inl ((mem_system_pullback (F a) T (t a)).mpr ⟨p a,ha,rfl⟩)
      exact Or.inr (by simp only [t,ha,map_zero])
    have hm (ij : Fin r × Fin r) := E.moderate_frame hu ij.1 ij.2
    have hd := (ht.eval hu hm (fun ij => hc ij.1 ij.2)).2
    have hn : Negligible I u g (fun a => eval (E.x a) (q a)) := by
      apply hd.congr
      filter_upwards [h] with a h
      have hv : eval₂ f (fun ij => R a ij.1 ij.2) (p a) = 0 := by
        rcases hp a with hp | hp
        · exact h _ hp
        rw [hp,eval₂_zero]
      have hx (v : Fin r × Fin r → ℂ) : eval v (t a) = eval₂ f v (p a) := by
        unfold t
        rw [eval_map]
        exact (eval₂Hom_bind₁ f v T _).trans (by simp [T])
      rw [hx,hx,hv,sub_zero,← he,eval_map]
      exact (eval₂Hom_bind₁ _ _ _ _).symm
    apply E.N.exactLocus hu.2 q hq
    apply E.gap q hq
    simpa only [sub_sub_cancel] using hn.sub hu (hq.eval hu E.sample.point E.close).2
  exact hh.mono fun a ha => (eventually_all_finset ((F a).pullback E.S)).mpr ha

end SectorJetData
end
end ZilberPink.Coordinates.Variation
