import ZilberPink.ClosedFamilyContinuityWindow
import ZilberPink.ClosedFamilyContinuityAdjoint

/-! Stability of the action on the monodromy Lie algebra requires no fullness assumption. -/

namespace ZilberPink.Coordinates.ClosedFamily

open Set Filter Function Matrix PuncturedLine DiskMetric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open PathCover AffineLine Arithmetic

variable {P : Finset ℂ} {V : Variation (model P) r} {x : punctured P}

theorem Sample.polarized (s : Sample x w a Q) (q : Surface x) : Polarized w a Q (s.frame q) := by
  have hp := s.V.polarized_weilFrame (x:=mark (s.e x)) (imagePath s.map q)
  rwa [s.weight,s.label,s.form] at hp

theorem stable_torus (hV : V.FullMonodromyLie (smooth P) (mark x)) (t : ℂ) :
    StableReading V x (fun B => torusOperator V.weight V.label B t) := by
  apply stableReading_of_limit
  intro α L s he hd q
  have hu : ∀ᶠ i in (L:Filter α), Equivariant (A:=plane P) (V.Q (mark x)) (V.integerPiMatrices (mark x)) (s i).frame :=
    .of_forall fun i => he i ▸ (s i).equivariant
  have hp := tendsto_deck (A:=plane P) hV continuous_coordinate (fun _ _ _ => coordinate_plot _ _) hd hu q
  exact torus_limit (F:=fun b : α × Surface x => (s b.1).frame b.2)
    (V.polarized_weilFrame (x:=mark x) q) (.of_forall fun i => (s i.1).polarized i.2) hp t

private theorem normalization {α : Type} (L : Ultrafilter α) (s : α → Samples V x)
    (he : ∀ i, (s i).rep = V.integerPiMatrices (mark x))
    (hd : ∀ q, HasDisk coordinate (L:Filter α) V.weight V.label (V.Q (mark x)) (fun i => (s i).frame) q)
    (q : Surface x) :
    ∃ (D : DeckFiltration (plane P) (mark x) V.weight V.label (V.Q (mark x))) (T : α → Mat r),
      D.IntegralAction (V.integerPiMatrices (mark x)) ∧
      (∀ i, Gauge (Set.range (imageMatrix (A:=plane P) (V.integerPiMatrices (mark x)))) (V.Q (mark x)) (T i)) ∧
      Tendsto (fun p : α × Surface x => parts V.label (T p.1 * (s p.1).frame p.2))
        ((L:Filter α) ×ˢ 𝓝 q) (𝓝 (parts V.label (D.H q))) := by
  let ρ := V.integerPiMatrices (mark x)
  let S := Set.range (imageMatrix (A:=plane P) ρ)
  choose T hT hm using fun i => exists_weakMinimum S (V.Q (mark x)) V.weight V.label ((s i).frame q)
  let F := fun i p => T i * (s i).frame p
  have hk (p : Surface x) : HasDisk coordinate (L : Filter α) V.weight V.label (V.Q (mark x)) F p :=
    (hd p).gauge (A:=plane P) hT
  have hu : ∀ᶠ i in (L : Filter α), Equivariant (A:=plane P) (V.Q (mark x)) ρ (F i) := by
    refine .of_forall fun i => (hT i).equivariant (A:=plane P) ?_
    unfold ρ
    exact he i ▸ (s i).equivariant
  obtain ⟨i,hi⟩ := hu.exists
  have hs : HasProjections S := by
    unfold S ρ
    rw [←he i]
    exact (s i).projections
  have hb := bounded_of_minimum hs hi.preservesForm (hk q).polarized
    (bound_deck (A:=plane P) continuous_coordinate hk hu q) (.of_forall hm)
  obtain ⟨D,hD,hj⟩ := exists_filtration_limit (A:=plane P) (fun _ _ _ => coordinate_plot _ _) hk hu
    (fun p => (compare_global continuous_coordinate hk p q).bounded (A:=plane P) hb)
  have hh := (hk q).joint (A:=plane P) continuous_coordinate hb (D.polarized q) (hj q)
  exact ⟨D,T,hD,hT,hh⟩

private theorem unchanged {X : Mat r} {t : ℂ} (ht : t ≠ 0) (hx : X ∈ V.loopSpan (mark x))
    (s : Samples V x) (he : s.rep=V.integerPiMatrices (mark x)) {T : Mat r}
    (hT : Gauge (Set.range (imageMatrix (A:=plane P) (V.integerPiMatrices (mark x)))) (V.Q (mark x)) T)
    (q : Surface x) :
    adjValue V.weight V.label t X (T * s.frame q) = adjValue V.weight V.label t X (s.frame q) := by
  have hx' := loopSpan_le_image (A:=plane P) hx
  rw [←he] at hx' hT
  exact hT.adjValue hx' (s.adjValue_mem ht hx' q)

theorem adjoint_tendsto {X : Mat r} {t : ℂ} (ht : t ≠ 0) (hx : X ∈ V.loopSpan (mark x))
    {α : Type} (L : Ultrafilter α) (s : α → Samples V x)
    (he : ∀ i, (s i).rep = V.integerPiMatrices (mark x))
    (hd : ∀ q, HasDisk coordinate (L:Filter α) V.weight V.label (V.Q (mark x)) (fun i => (s i).frame) q)
    (q : Surface x) : Tendsto (fun p : α × Surface x => adjValue V.weight V.label t X ((s p.1).frame p.2))
      ((L:Filter α) ×ˢ 𝓝 q) (𝓝 (adjValue V.weight V.label t X (V.weilFrame q))) := by
  obtain ⟨D,T,hD,hT,hh⟩ := normalization (V:=V) (x:=x) L s he hd q
  let G := fun b : α × Surface x => T b.1 * (s b.1).frame b.2
  have hp : ∀ b, Polarized V.weight V.label (V.Q (mark x)) (G b) :=
    fun b => (hT b.1).polarized ((s b.1).polarized b.2)
  have hc := adjValue_limit (F:=G) (l:=(L:Filter α) ×ˢ 𝓝 q) (D.polarized q) (.of_forall hp) hh ht X
  rw [deck_adjValue_unique (A:=plane P) (V:=V) (z:=mark x) D hD q ht hx] at hc
  exact hc.congr' (.of_forall fun b => unchanged ht hx (s b.1) (he b.1) (hT b.1) b.2)

theorem stable_adjoint {X : Mat r} {t : ℂ} (ht : t ≠ 0) (hx : X ∈ V.loopSpan (mark x)) :
    StableReading V x (adjValue V.weight V.label t X) := by
  apply stableReading_of_limit
  intro α L s he hd q
  exact adjoint_tendsto ht hx L s he hd q

end
end ZilberPink.Coordinates.ClosedFamily
