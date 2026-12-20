import ZilberPink.SpinJetCoherent
import ZilberPink.SpinInnerAgrees

/-!
# The unramified comparison sites of an adapted ternary system
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open AffineLine PlaneVariation Infinitesimal
variable {P : Finset ℂ} {V : Variation (model P) 3} {δ : ArithmeticDerivation}
    {A B : ℂ → Mat 3} {x : ℂ} {i : Space P} {j : Fin 3}

structure Active (C : Realization V A) (i : Space P) (j : Fin 3) (t : ℂ) : Prop where
  marked : Marked V i j (C.C i) t
  linear : LinearAt A (C.C i) t
  det : (C.C i t).det ≠ 0
  agrees : Agrees C i t
  ray : MovingRay V.label (V.Q i) (V.H i (line P t)) (highColumn j (C.C i)) t

def Canonical (C : Realization V A) (j : Fin 3) (δ : ArithmeticDerivation) (B : ℂ → Mat 3) (x : ℂ) : Prop :=
  ∃ i, (∀ᶠ t in 𝓝 x, Active C i j t) ∧ Neutral (V.Q i) (highColumn j (C.C i)) (discrepancy δ (C.C i) B) x

variable {C : Realization V A}

theorem Canonical.near (h : Canonical C j δ B x) : ∀ᶠ t in 𝓝 x, Canonical C j δ B t := by
  obtain ⟨i,hi,hn⟩ := h
  filter_upwards [hi.eventually_nhds,hn.near] with t ht hu
  exact ⟨i,ht,hu⟩

theorem active_near (h : FlatForm.Adapted C (fun _ => 1)) (hw : V.weight = 0) (hs : Shape V.label)
    (hj : V.label j = 1) (hp : 0 < V.data.p (whole (Space P))) (i : Space P) :
    ∀ᶠ t in 𝓝[≠] (coord i), ∀ᶠ u in 𝓝 t, Active C i j u := by
  have ht := column_in_top C i j h hs hj
  have hq : ∀ᶠ t in 𝓝 (coord i), pairing (V.Q i) (highColumn j (C.C i) t) (highColumn j (C.C i) t) = 0 := by
    filter_upwards [ht] with t ht
    exact (V.polarized _ _ ht.1).orthogonal _ _ _ _ ht.2 ht.2 (by omega)
  have he : ∀ᶠ t in 𝓝[≠] (coord i), Active C i j t := by
    filter_upwards [moving_column C i j h hw hs hj hp,ht.filter_mono nhdsWithin_le_nhds,
      (agrees_near C i).filter_mono nhdsWithin_le_nhds,(C.equation_near i).filter_mono nhdsWithin_le_nhds,
      (analytic_highColumn C i j).eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      hq.eventually_nhds.filter_mono nhdsWithin_le_nhds,
      ((PathCover.isOpen_punctured P).eventually_mem (coord_notMem i)).filter_mono nhdsWithin_le_nhds]
      with t hm ht hg hd ha hn hP
    have hB := V.polarized _ _ ht.1
    rw [hw] at hB
    exact ⟨⟨hP,ht⟩,hd.2,hd.1,hg,hB,hs,ha,high_ne_zero hd.1,ht.2,hm,hn⟩
  filter_upwards [(eventually_nhdsWithin_iff.mp he).eventually_nhds.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t h ht
  exact (eventually_ne_nhds ht).mp h

end
end ZilberPink.Fuchsian.SpinSquare
