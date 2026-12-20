import ZilberPink.ClosedFamilyMetric
import ZilberPink.ClosedFamilyHorizontal

/-! Closedness of the space of horizontal filtrations for a fixed
integral action and locally uniform chart domains. -/

namespace ZilberPink.Coordinates.ClosedFamily

open Set Filter Function Matrix PuncturedLine DiskMetric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open PathCover Arithmetic

variable {A : ModelObj} {z : A.X} {α : Type} {l : Filter α} [l.NeBot] {H : α → A.Universal z → Mat r}
    {c : A.Universal z → ℂ} {ρ : A.M.Loops z →* Square ℤ r} {B : Mat r}

theorem integralAction_limit (he : ∀ᶠ i in l, Equivariant Q ρ (H i))
    (D : DeckFiltration A z w a Q)
    (ht : ∀ q, Tendsto (fun i => parts a (H i q)) l (𝓝 (parts a (D.H q)))) : D.IntegralAction ρ := by
  intro g
  obtain ⟨i,hi⟩ := he.exists
  obtain ⟨e,he',_,hq,_⟩ := hi g
  change D.Respects g (imageMatrix ρ g)
  rw [←he']
  refine ⟨hq,fun q p => ?_⟩
  have hd : (e.l * D.H (deck g q)).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero e.det_left_ne_zero (D.polarized _).basis
  have h : parts a (e.l * D.H (deck g q)) = parts a (D.H q) := by
    funext k
    rw [parts_conjugate]
    have h₁ := ((tendsto_pi_nhds.mp (ht (deck g q)) k).const_mul e.l).mul_const e.l⁻¹
    have h₂ := tendsto_pi_nhds.mp (ht q) k
    have hh : (fun i => e.l * parts a (H i (deck g q)) k * e.l⁻¹) =ᶠ[l] fun i => parts a (H i q) k := by
      filter_upwards [he] with i hi
      obtain ⟨u,hu,_,_,hk⟩ := hi g
      rw [← parts_conjugate,he',←hu,hk]
    exact tendsto_nhds_unique (h₁.congr' hh) h₂
  rw [←pieces_eq_of_parts hd (D.polarized q).basis h p]
  exact (columnSpace_mul ..).symm

def IsCoordinate (c : A.Universal z → ℂ) :=
  ∀ d (f : Vec d → A.X) (g : Vec d → A.Universal z), A.M.Plot f →
    (∀ t, (g t).proj = A.M.point (f t)) → AnalyticAt ℂ (c ∘ g) 0

theorem exists_filtration (hc : Continuous c) (ha : IsCoordinate c) (hh : ∀ q, HasDisk c l w a Q H q)
    (he : ∀ᶠ i in l, Equivariant Q ρ (H i)) (hB : Polarized w a Q B)
    (hspan : torusOperator w a B Complex.I ∈ Submodule.span ℂ (Set.range (imageMatrix ρ))) :
    ∃ D : DeckFiltration A z w a Q, D.IntegralAction ρ := by
  obtain ⟨L,hL⟩ := exists_ultrafilter_le l
  have hk (q) : HasDisk c (L : Filter α) w a Q H q := by
    obtain ⟨U,b,ho,hx,hu,hv⟩ := hh q
    exact ⟨U,b,ho,hx,hu,hv.filter_mono hL⟩
  have hu := he.filter_mono hL
  have hb := bounded_deck hc hk hu hB hspan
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
  exact ⟨D,integralAction_limit hu D ht⟩

end
end ZilberPink.Coordinates.ClosedFamily
