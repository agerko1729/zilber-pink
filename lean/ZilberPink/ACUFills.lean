import ZilberPink.ACUOverlap

/-!
# An active analytic arc fills a regular curve germ

This applies at ramification points as well. The scalar
coordinate of a regular image is open along any varying arc.
-/

namespace ZilberPink.Coordinates.DomainQuotient

open Filter Set PeriodEnds
open scoped Topology

variable {r k : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} {D : Set (polarizedFrames w a Q)}
    {A : Set (DomainQuotient Γ D)} {q : ℂ → DomainQuotient Γ D} {t : ℂ}

theorem EmbeddingChart.arc_fills (L : EmbeddingChart (q t) k)
    (hc : ContinuousAt q t) (ha : AnalyticAt ℂ (L.coord ∘ q) t)
    (hm : ∀ᶠ s in 𝓝 t, q s ∈ A) (hv : Varies q t) (hr : Regular A (q t) 1) :
    map q (𝓝 t) = 𝓝[A] (q t) := by
  have hle : map q (𝓝 t) ≤ 𝓝[A] (q t) := tendsto_nhdsWithin_iff.mpr ⟨hc,hm⟩
  obtain ⟨f,g,hf,_,_,_,_,he,_⟩ := hr
  let v := fun x => f x 0
  let u := fun s : ℂ => g (fun _ => s)
  obtain ⟨F,hF,hF'⟩ := L.factors _ L.mem A v (hf.component 0)
  have hF'' : F ∘ L.coord =ᶠ[𝓝[A] (q t)] v := eventually_nhdsWithin_iff.mpr hF'
  have hu : ∀ᶠ y in 𝓝[A] (q t), u (v y) = y := by
    filter_upwards [eventually_nhdsWithin_iff.mpr he] with y hy
    change g (fun _ => f y 0) = y
    rw [show (fun _ => f y 0) = f y from funext fun i => congrArg (f y) (Subsingleton.elim _ _),hy]
  have hq : AnalyticAt ℂ (v ∘ q) t := (hF.comp_of_eq ha rfl).congr (hle hF'')
  have hopen : 𝓝 (v (q t)) ≤ map (v ∘ q) (𝓝 t) := by
    rcases hq.eventually_constant_or_nhds_le_map_nhds with he | he
    · have hh : ∀ᶠ s in 𝓝 t, u (v (q s)) = q s := hle hu
      obtain ⟨s,hs,hh',he⟩ := (hv.and_eventually (hh.and he)).exists
      exact (hs (hh'.symm.trans ((congrArg u he).trans hh.self_of_nhds))).elim
    exact he
  have ht : Tendsto v (𝓝[A] (q t)) (𝓝 (v (q t))) := by
    have h := (hF.continuousAt.comp (L.continuous _ L.mem)).tendsto
    rw [show (F ∘ L.coord) (q t) = v (q t) from hF'.self_of_nhds hm.self_of_nhds] at h
    exact (h.mono_left nhdsWithin_le_nhds).congr' hF''
  refine le_antisymm hle (fun B hB => ?_)
  have hsub : ∀ᶠ s in 𝓝 (v (q t)), u s ∈ B := by
    apply hopen
    change ∀ᶠ s in 𝓝 t, u (v (q s)) ∈ B
    filter_upwards [show ∀ᶠ s in 𝓝 t, u (v (q s)) = q s from hle hu,
      show ∀ᶠ s in 𝓝 t, q s ∈ B from hB] with s he h
    rwa [he]
  exact (hu.and (ht.eventually hsub)).mono fun _ h => h.1 ▸ h.2

end ZilberPink.Coordinates.DomainQuotient
