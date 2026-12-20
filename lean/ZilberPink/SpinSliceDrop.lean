import ZilberPink.PeriodExcessDrops
import ZilberPink.GOTransport
import ZilberPink.AffineLine

/-! Points where a line meets a special subvariety are special if it leaves the transported locus. -/

namespace ZilberPink.Coordinates.Variation

open Set Function
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

theorem exists_closed_of_special_drop {Y : Subvariety B.X} (hY : Y ∈ V.data.special) (hy : Y ≠ whole B.X) :
    ∃ S : Set B.X, IsClosed S ∧ S ≠ univ ∧
      ∀ (P : Finset ℂ) (f : AffineLine.Space P → B.X) (hf : (AffineLine.model P).RegularInCharts B.M f)
        (x u : AffineLine.Space P), f u ∈ (Y : Set B.X) → f x ∉ S → point u ∈ (V.pullback hf).data.special := by
  obtain ⟨y,hy',hm⟩ := (V.group_isGreatest Y).1
  let S := V.transported y (V.markedGroup y y)
  have hS : (Y : Set B.X) ⊆ S := V.subset_transported_of_max_smooth B.smooth hy' (V.covers y) hm
  refine ⟨S,V.closedTransported B.smooth y y (V.covers y),?_,?_⟩
  · intro hs
    obtain ⟨z,_,hz⟩ := (V.group_isGreatest (whole B.X)).1
    have h : z ∈ S := hs.symm ▸ mem_univ _
    have he : V.dimPointLie z ≤ V.dimPointLie y := V.transported_rank (V.markedGroup_rational (V.covers y)) h
    have hle : V.data.g (whole B.X) ≤ V.data.g Y := (hz.ge.trans he).trans hm.le
    exact hY _ (lt_of_le_of_ne (le_whole _) hy) (hle.antisymm (V.group_mono (le_whole _)))
  intro P f hf x u hu hx Z hZ he
  let W := V.pullback hf
  have hwhole : Z = whole (AffineLine.Space P) := by
    by_contra hn
    have hh := sdim_strictMono (AffineLine.smooth P).1
    have h₁ := hh hZ
    have h₂ := hh (lt_of_le_of_ne (le_whole Z) hn)
    have h₀ : 0 ≤ sdim (point u) := Int.natCast_nonneg _
    have hd := AffineLine.sdim_whole P
    omega
  subst Z
  obtain ⟨a,ha,hm'⟩ := (W.group_isGreatest (point u)).1
  change a = u at ha
  subst a
  have hw := W.subset_transported_of_max_smooth (AffineLine.smooth P) (Y:=whole (AffineLine.Space P))
    (mem_univ u) (W.covers u) (hm'.trans he.symm) (mem_univ x)
  apply hx
  apply V.transported_subset_of_mem (V.covers (f u)) (hS hu)
  exact (V.mem_transported_iff (V.covers (f x))).mpr ((W.mem_transported_iff (W.covers x)).mp hw)

end
end ZilberPink.Coordinates.Variation
