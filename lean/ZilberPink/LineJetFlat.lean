import ZilberPink.LineJetState
import ZilberPink.GaugeRigidityLocal

/-! The moving bracket is constant in a horizontal frame at any ordinary point. -/

namespace ZilberPink.Fuchsian.FilteredLine.LineJet

open Filter Coordinates AffineLine DiskFlow
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {x : ℂ} {A : Data r}

def Flow.Flat (F : Flow A x) : Prop :=
  ∀ᶠ t in 𝓝 x, BracketMap (F.U t) (bracket A x) (bracket A t)

theorem Flow.normalized (F : Flow A x) {W : ℂ → Mat r}
    (hW : ∀ᶠ t in 𝓝 x, Fundamental (A none) W t) :
    F.U =ᶠ[𝓝 x] fun t => W t * (W x)⁻¹ := by
  have h₁ : ∀ᶠ t in 𝓝 x, Fundamental (fun _ => (0 : Mat r)) (fun _ => 1) t :=
    .of_forall fun t => ⟨by simp,by simpa using hasDerivAt_const t (1 : Mat r)⟩
  have h₂ : ∀ᶠ t in 𝓝 x, Between (fun _ => (0 : Mat r)) (A none) F.U t :=
    F.equation.mono fun _ ht => by simpa only [Between,mul_zero,sub_zero] using ht.2
  filter_upwards [connected_germ h₁ hW h₂] with t ht
  simpa only [connect,F.initial,mul_one,inv_one] using ht

variable {V : Variation (model P) r} {z : Space P} {D : V.MonodromySplit (smooth P) z}
    {b : Fin D.s → ℤ} {U : Data D.s}

theorem Flow.flat_of_presents (F : Flow U x) (h : Presents D b U) (hx : x ∉ P) : F.Flat := by
  obtain ⟨_,_,C,_,hb⟩ := h
  let W := D.moving.variation
  let w := PlaneVariation.line P x
  have hw : coord w = x := PlaneVariation.coord_line hx
  have hm : (model P).Near w (fun y => BracketMap (C.C w (coord y)) (D.E.br ℂ) (bracket U (coord y))) := by
    apply ((W.open_connectedPatch (smooth P) w w (W.mem_connectedPatch w)).and (C.overlap w)).mono
    rintro y ⟨hy,he⟩
    obtain ⟨γ,hγ⟩ := W.exists_transition_path (W.mem_connectedPatch y) hy
    rw [← he (W.connectedPatch_subset w hy),← hγ]
    have hk : BracketMap (C.C y (coord y)) (D.E.br ℂ) (bracket U (coord y)) :=
      fun u v => ((C.bracket_frame _ y u v).symm).trans (hb y _ _)
    exact hk.mul (D.transport_preserves_bracket γ)
  have hn := ((model P).eventually_point_iff w
    (fun y => BracketMap (C.C w (coord ((model P).value y))) (D.E.br ℂ) (bracket U (coord ((model P).value y))))).mpr hm
  have he := (PlaneVariation.line_curve P x hx).continuousAt.eventually hn
  have h₀ : BracketMap (C.C w x) (D.E.br ℂ) (bracket U x) := by simpa only [hw] using hm.self
  have hf : ∀ᶠ t in 𝓝 x, Fundamental (U none) (C.C w) t := by
    simpa only [hw,Fundamental] using C.equation_near w
  filter_upwards [F.normalized hf,he,P.finite_toSet.isClosed.isOpen_compl.eventually_mem hx] with t ht hu hp
  rw [ht]
  have hg : BracketMap (C.C w t) (D.E.br ℂ) (bracket U t) := by
    simpa only [Function.comp_apply,ProjectiveModel.value_point,PlaneVariation.coord_line hp] using hu
  exact hg.mul (h₀.inv hf.self_of_nhds.1)

end
end ZilberPink.Fuchsian.FilteredLine.LineJet
