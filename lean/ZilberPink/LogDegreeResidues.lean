import ZilberPink.LogDegreeBound
import ZilberPink.LogDegreeScaled

/-!
# Simple finite poles and a diagonalized transition at infinity
-/

namespace ZilberPink.Coordinates.LogDegree

open Filter Matrix Fuchsian
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {A K C : ℂ → Mat r} {L : Mat r} {a : Fin r → ℤ}

def LocalResidue (A : ℂ → Mat r) (p : ℂ) : Prop :=
  ∃ (K : ℂ → Mat r) (L : Mat r),
    AnalyticAt ℂ K p ∧ (K p).det ≠ 0 ∧ Strip L ∧ ResidueFrame A p K L

theorem presentation_of_residues (h : ∀ p ∉ P, AnalyticAt ℂ A p) (hf : ∀ p ∈ P, LocalResidue A p)
    (hi : ResidueFrame (atInfinity A) 0 C L) (hs : Strip L)
    (he : C =ᶠ[𝓝[≠] 0] fun t => K t * scale a t)
    (ha : AnalyticAt ℂ K 0) (hn : (K 0).det ≠ 0) :
    Nonempty (Presentation P A a) := by
  have ht (p) : ∃ R : Mat r, p ∈ P → Strip R ∧ ∃ g : ℂ → Mat r,
      AnalyticAt ℂ g p ∧ g p = R ∧ ∀ᶠ z in 𝓝[≠] p, (z-p) • A z = g z := by
    by_cases hp : p ∈ P
    · obtain ⟨T,M,ht,hu,hm,hh⟩ := hf p hp
      exact ⟨(T p)⁻¹*M*T p,fun _ => ⟨hm.conjugate hu,transport T M p,
        analytic_transport ht hu,transport_center ..,finite_gauge hh⟩⟩
    exact ⟨0,fun hh => (hp hh).elim⟩
  choose R hR using ht
  refine ⟨⟨R,(K 0)⁻¹*L*K 0,?_,fun p hp => (hR p hp).1,hs.conjugate hn,
    fun t => indices a - transport K L 0 t,?_,?_,scaled_leading hi he ha hn⟩⟩
  · intro i j
    refine ⟨fun z hz => analytic_entry (h z hz) i j,fun z hz => ?_⟩
    obtain ⟨g,hg,he,h'⟩ := (hR z hz).2
    exact ⟨fun t => g t i j,analytic_entry hg i j,congrArg (fun M : Mat r => M i j) he,
      h'.mono fun _ ht => congrArg (fun M : Mat r => M i j) ht⟩
  · intro i j
    exact analytic_entry (analyticAt_const.sub (analytic_transport ha hn)) i j
  change indices a - transport K L 0 0 = indices a - _
  rw [transport_center]

end
end ZilberPink.Coordinates.LogDegree
