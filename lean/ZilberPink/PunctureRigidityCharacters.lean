import ZilberPink.ScottMotionArithmetic
import ZilberPink.OCBasis

/-!
# Physical rigidity and the possible characters for prescribed meridian classes
-/

namespace ZilberPink.ScottMotion

open Set Filter Function Matrix Coordinates Fuchsian
open PlaneVariation Infinitesimal LogDegree AffineLine PathCover Physical RiemannCover.Inertia Energy.Characters
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r n : ℕ} {P : Finset ℂ} {x : punctured P} (b : MeridianCircuit x n)
    (V : Variation (model P) r)

def peripheralClass : Set (FundamentalGroup (punctured P) x →* Mat r) :=
  {ρ | ∀ i, Similar (ρ (b.loop i)) (V.loopMatrices (classicalLine P) x (b.loop i))}

/-- Each competing complex representation with the prescribed local classes
has a single global intertwiner with the original representation. -/
def PhysicallyRigid : Prop :=
  ∀ ρ ∈ peripheralClass b V, ∃ T : Mat r, T.det ≠ 0 ∧ ∀ g, ρ g * T = T * V.loopMatrices (classicalLine P) x g

def traceValues (g : FundamentalGroup (punctured P) x) : Set ℂ :=
  (fun ρ : FundamentalGroup (punctured P) x →* Mat r => (ρ g).trace) '' peripheralClass b V

theorem physicallyRigid_of_index (hi : Scott.Irreducible (V.loopMatrices (classicalLine P) x))
    (hr : ∑ i, Scott.codim (V.loopMatrices (classicalLine P) x (b.loop i)) < 2*(r*r)) :
    PhysicallyRigid b V := by
  intro ρ hρ
  obtain ⟨T,hT,ht⟩ := b.circuit.similar (τ:=ρ) hi hr (fun i => by
    obtain ⟨T,hT,ht⟩ := (hρ i).symm
    exact ⟨T,(isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hT),ht⟩)
  exact ⟨T,((isUnit_iff_isUnit_det _).mp hT).ne_zero,ht⟩

variable {b V}

theorem PhysicallyRigid.finite (h : PhysicallyRigid b V) (g : FundamentalGroup (punctured P) x) :
    (traceValues b V g).Finite := by
  refine (finite_singleton (V.loopMatrices (classicalLine P) x g).trace).subset ?_
  rintro z ⟨ρ,hρ,rfl⟩
  obtain ⟨T,hT,ht⟩ := h ρ hρ
  exact Scott.trace_eq_of_similar ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hT)) (ht g)

theorem traceValues_stable {g : FundamentalGroup (punctured P) x} {z : ℂ}
    (hz : z ∈ traceValues b V g) (σ : ArithmeticAut) : σ z ∈ traceValues b V g := by
  obtain ⟨ρ,hρ,rfl⟩ := hz
  let f : Mat r →+* Mat r := σ.toRingHom.mapMatrix
  refine ⟨f.toMonoidHom.comp ρ,?_,(AddMonoidHom.map_trace σ.toRingHom.toAddMonoidHom (ρ g)).symm⟩
  intro i
  obtain ⟨T,hT,ht⟩ := hρ i
  let B := V.loopMatrices (classicalLine P) x (b.loop i)
  have he : f B = B := by
    obtain ⟨A,hA⟩ := V.loopMatrices_integral (classicalLine P) x (b.loop i)
    change A.map _ = B at hA
    rw [← hA]
    ext u v
    exact map_intCast σ (A u v)
  refine ⟨f T,?_,?_⟩
  · rw [show (f T).det = σ T.det from (RingHom.map_det σ.toRingHom T).symm]
    exact (map_ne_zero σ).mpr hT
  change B * f T = f T * f (ρ (b.loop i))
  rw [← he,← map_mul,← map_mul]
  exact congrArg f ht

theorem traceValues_algebraic {g : FundamentalGroup (punctured P) x}
    (hc : (traceValues b V g).Countable) {z : ℂ} (hz : z ∈ traceValues b V g) : IsAlgebraic ℚ z := by
  apply algebraic_of_countable_orbit
  refine hc.mono ?_
  rintro _ ⟨σ,rfl⟩
  exact traceValues_stable hz σ

variable {A : ℂ → Mat r} {d : Fin r → ℤ}

theorem motion_of_countable (hc : ∀ g, (traceValues b V g).Countable)
    (C : Realization V A) (hn : NormalSplit P A d) : AlgebraicMotion C hn x := by
  intro σ y e _ he hm g
  exact traceValues_algebraic (hc g) ⟨moved C hn σ e,paired C hn σ b e he hm,rfl⟩

theorem PhysicallyRigid.motion (h : PhysicallyRigid b V)
    (C : Realization V A) (hn : NormalSplit P A d) : AlgebraicMotion C hn x :=
  motion_of_countable (fun g => (h.finite g).countable) C hn

end
end ZilberPink.ScottMotion
