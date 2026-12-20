import ZilberPink.TubeEnvelopeFamily
import ZilberPink.TubeEnvelopeOpen

/-!
# Realization of an arbitrary finite configuration with a constant algebraic mark
-/

namespace ZilberPink.Coordinates.TubeModel

open Set Function Fuchsian.Infinitesimal.Equations
noncomputable section

theorem exists_ordered_envelope (P : Finset ℂ) {w : ℂ} (hw : IsAlgebraic ℚ w) (hn : w ∉ P) :
    ∃ D : Envelope P w, sdim (whole D.T.X) ≤ P.card ∧
      Injective (fun t => D.T.M.chart D.j t ∘ D.s) ∧ D.T.M.chart D.j (D.T.M.value D.b) ∘ D.s = numbered P := by
  obtain ⟨A,ha,j,s,x,hj,he,hi,hd⟩ := exists_affine_tuple (numbered P)
  have hx : x ∈ admissible (j:=j) s w := by
    refine ⟨he.symm ▸ numbered_injective,fun i h => hn ?_⟩
    rw [← h]
    change (A.M.chart j x ∘ s) i ∈ P
    rw [he]
    exact (numbering P i).property
  obtain ⟨L,b,hb,hg,hu⟩ := exists_envelope_open ha x (admissible_open ha hj s w)
    (admissible_invariant ha hj s w hw) hx
  have hj' : ∀ z, L.obj.M.rep z j ≠ 0 := fun z => hj (L.val z)
  have h : ∀ z : L.obj.X, z ∈ admissible (T:=L.obj) (j:=j) s w := fun z => hu z.property.1
  have he' : L.obj.M.chart j b ∘ s = numbered P := by
    change A.M.chart j (L.val b) ∘ s = _
    rw [hb,he]
  let D := makeEnvelope L.stable hj' P s w h b hg he'
  refine ⟨D,?_,hi.comp L.val_injective,he'⟩
  change sdim (whole L.obj.X) ≤ _
  rw [L.dimension,← hd]
  exact (sdim_strictMono A.smooth.1).monotone (le_whole _)

theorem exists_envelope (P : Finset ℂ) {w : ℂ} (hw : IsAlgebraic ℚ w) (hn : w ∉ P) :
    Nonempty (Envelope P w) :=
  ⟨(exists_ordered_envelope P hw hn).choose⟩

end
end ZilberPink.Coordinates.TubeModel
