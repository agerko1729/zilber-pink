import ZilberPink.ClosedFamilyGaugeCompact

/-! After normalization, the common integral deck representation is realized by a polarized horizontal limit. -/

namespace ZilberPink.Coordinates.ClosedFamily

open Set Filter Function Matrix PuncturedLine DiskMetric
open scoped Topology Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

local notation "Qc" => Q.map (algebraMap ℚ ℂ)
local notation "cc" => starRingEnd ℂ

open PathCover Arithmetic

variable {A : ModelObj} {z : A.X} {α : Type} {l : Filter α} [l.NeBot] {H : α → A.Universal z → Mat r}
    {c : A.Universal z → ℂ} {ρ : A.M.Loops z →* Square ℤ r}

theorem Equivariant.preservesForm {F : A.Universal z → Mat r} (h : Equivariant Q ρ F) :
    PreservesForm (Set.range (imageMatrix ρ)) Q := by
  rintro T ⟨g,rfl⟩
  obtain ⟨e,he,_,hQ,_⟩ := h g
  rw [←he]
  refine ⟨e.det_left_ne_zero,?_,(pairing_isometry_iff Q Q e.l).mp hQ,by simp⟩
  ext i j
  obtain ⟨q,hq⟩ := e.l_rat i j
  simp [←hq]

theorem exists_filtration_limit {L : Ultrafilter α} (ha : IsCoordinate c)
    (hk : ∀ q, HasDisk c (L:Filter α) w a Q H q)
    (hu : ∀ᶠ i in (L:Filter α), Equivariant Q ρ (H i))
    (hb : ∀ q, Bounded (L:Filter α) w a Q (fun i => H i q)) :
    ∃ D : DeckFiltration A z w a Q, D.IntegralAction ρ ∧
      ∀ q, Tendsto (fun i => parts a (H i q)) (L:Filter α) (𝓝 (parts a (D.H q))) := by
  choose F hp ht using fun q => (hb q).frame (hk q).polarized
  have hd {d : ℕ} (f : Vec d → A.X) (g : Vec d → A.Universal z) (hf : A.M.Plot f)
      (hg : ContinuousAt g 0) (he : ∀ t, (g t).proj = A.M.point (f t)) : ∃ B, HorizontalFrame a (F ∘ g) B := by
    obtain ⟨U,b,ho,hx,hu,hv⟩ := hk (g 0)
    have h : HorizontalAt w a Q (F ∘ b) (c (g 0)) :=
      horizontal_limit ho hx hv (fun t _ => hb (b t)) (fun t _ => hp (b t)) (fun t _ => ht (b t))
    obtain ⟨B,hB⟩ := (horizontal_source h).2 (c ∘ g) (ha _ _ _ hf he) rfl
    refine ⟨B,hB.analytic,?_,hB.horizontal⟩
    filter_upwards [hB.flags,hg.eventually hu] with t ht he
    simpa only [Function.comp_apply,he] using ht
  let D : DeckFiltration A z w a Q := ⟨F,hp,hd⟩
  exact ⟨D,integralAction_limit hu D ht,ht⟩

theorem exists_filtration_of_projections (hc : Continuous c) (ha : IsCoordinate c)
    (hh : ∀ q, HasDisk c l w a Q H q) (he : ∀ᶠ i in l, Equivariant Q ρ (H i))
    (hs : HasProjections (Set.range (imageMatrix ρ))) :
    ∃ D : DeckFiltration A z w a Q, D.IntegralAction ρ := by
  obtain ⟨L,hL⟩ := exists_ultrafilter_le l
  let p := PathCover.point (A.M.point z)
  let S := Set.range (imageMatrix ρ)
  choose T hT hm using fun i => exists_weakMinimum S Q w a (H i p)
  let F := fun i q => T i * H i q
  have hk (q) : HasDisk c (L : Filter α) w a Q F q := by
    obtain ⟨U,b,ho,hx,hu,hv⟩ := (hh q).gauge hT
    exact ⟨U,b,ho,hx,hu,hv.filter_mono hL⟩
  have hu : ∀ᶠ i in (L : Filter α), Equivariant Q ρ (F i) :=
    (he.filter_mono hL).mono fun i hi => (hT i).equivariant hi
  obtain ⟨i,hi⟩ := hu.exists
  have hp := bounded_of_minimum hs hi.preservesForm (hk p).polarized (bound_deck hc hk hu p) (.of_forall hm)
  obtain ⟨D,hD,_⟩ := exists_filtration_limit ha hk hu (fun q => (compare_global hc hk q p).bounded hp)
  exact ⟨D,hD⟩

end
end ZilberPink.Coordinates.ClosedFamily
