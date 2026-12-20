import ZilberPink.InfinitesimalPacket
import ZilberPink.InfinitesimalSeparation
import ZilberPink.InfinitesimalPresentation

/-!
# Isomonodromy at the presentation of an integral variation on a punctured line
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}

variable (V : Variation (AffineLine.model P) r) {b : ℕ}

/-- There is a chart of the arithmetic relations through a normalized
presentation of the given variation. The framed monodromy of the
connection has analytic product coordinates there. The connection
is realized by V at the center. Nearby presentations are *not*
asserted to underlie variations. -/
theorem variation_leaves (x : punctured P) (hx : IsAlgebraic ℚ x.val) (extra : Vec b) :
    ∃ (d : Fin r → ℤ) (w : Space d P.card) (R : Realization V (fun t => system d P.card (w,t)))
      (n : ℕ) (D : Specialization.Chart (assemblePacket w (numbered P) extra) n),
      R.C (AffineLine.of x.val x.property) x.val = framePart w ∧ D.Regular ∧
      (∀ γ : Path x x, returnMatrix (fun t => system d P.card (w,t)) γ (framePart w) =
        V.loopMatrices (AffineLine.classicalLine P) x (.fromPath (.mk γ))) ∧
      ∃ (S : Set (Path x x)) (_ : Fintype S),
        ArithmeticLeaves D (returns S (packetSystem D)) ∧
        ConstantRank.ProductChart (returns S (packetSystem D)) 0 ∧ ∀ᶠ t in 𝓝 (0 : Vec n),
          OnProfile (packetSystem D) (packetPoles D) t ∧ MovingTests (punctures (packetPoles D) t) x S ∧
          AnalyticAt ℂ (returns S (packetSystem D)) t ∧
          (fderiv ℂ (returns S (packetSystem D)) t).toLinearMap.ker = (tangentMap (packetSystem D) x.val t).ker := by
  obtain ⟨d,w,R,hs,hn,hf⟩ := exists_presentation V x
  obtain ⟨n,D,hD⟩ := Specialization.exists_regular_chart (assemblePacket w (numbered P) extra)
  refine ⟨d,w,R,n,D,hf,hD,fun γ => ?_,?_⟩
  · rw [← hf]
    exact R.returnMatrix_eq_betti γ
  have he : punctures (packetPoles D) 0 = P := by rw [punctures,packet_poles,numbered_image]
  have hg : OnProfile (packetSystem D) (packetPoles D) 0 := by
    constructor
    · rw [packet_poles]; exact numbered_injective
    · rw [packet_system,← hf]; exact R.det (AffineLine.of x.val x.property)
    · rw [packet_system,he]; exact hs
    · rw [packet_system,he]; exact hn
  exact monodromy_leaves hD (fun i => packet_regular D (.inl i)) (fun i => packet_regular D (.inr (.inl i))) hg he x hx

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
