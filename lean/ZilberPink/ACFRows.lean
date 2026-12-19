import ZilberPink.ACFDetection
import ZilberPink.ACCBoundedRows

/-!
# What a failure of polynomially bounded rows would produce

No marker or packet laws are assumed in the obstruction
theorem. It identifies the finite-subgroup configuration
that arithmetic comparison would have to rule out.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace SubspaceDetection

open ShortRows

open Filter

variable {q : ℕ} {Γ : ℕ → Type} [∀ i, Group (Γ i)]
    (I : Ultrafilter ℕ) (u : ℕ → ℕ) (A : ∀ i, Action (Γ i) (Space q))
    (F : ℕ → Frame q) (J : ℕ → Finset (Fin q))

variable {I u A}

theorem obstruction_of_not_detecting (hu : Tendsto u (I : Filter ℕ) atTop)
    (h : ¬ InvariantDetection I u (fun i => Nat.clog 2 (u i)) A) :
    ∃ (F : ℕ → Frame q) (J : ℕ → Finset (Fin q)), Subpower I (fun i => (F i).weight) u ∧
      ∀ t M, Nonempty (Obstruction I u A F J t M) := by
  unfold InvariantDetection at h
  obtain ⟨F,hn⟩ := not_forall.mp h
  obtain ⟨J,hn⟩ := not_forall.mp hn
  obtain ⟨Δ,hn⟩ := not_forall.mp hn
  obtain ⟨hF,hn⟩ := Classical.not_imp.mp hn
  obtain ⟨hd,hn⟩ := Classical.not_imp.mp hn
  obtain ⟨hl,hn⟩ := Classical.not_imp.mp hn
  exact ⟨F,J,hF,fun t M => obstruction_of_failure hu (clog_bounds hu) hF (hd.mono fun _ hi => hi.2) hl hn t M⟩

end SubspaceDetection

namespace MatrixRows

open ShortRows Filter
open scoped Topology

variable {Γ : ℕ → Type} [∀ i, Group (Γ i)] {r d : ℕ} {I : Ultrafilter ℕ} {u m : ℕ → ℕ}
    {τ : ∀ i, Γ i →* Matrix (Fin r) (Fin r) R}

open Coordinates SubspaceDetection

variable {G : ℕ → Set (Mat r)}

theorem polynomial_rows_of_markers (hu : Tendsto u (I : Filter ℕ) atTop)
    (hc : ∀ w, Tendsto w (I : Filter ℕ) atTop → Subpower I u w →
      MarkerComparison I w (fun i => coefficientAction (τ i) d))
    (hg : ∀ᶠ i in (I : Filter ℕ), RationalGroup (G i)) (he : ∀ᶠ i in (I : Filter ℕ), EquationsAgree (τ i) d (G i)) :
    ∃ t : ℕ, ∀ᶠ i in (I : Filter ℕ), BoundedRows (G i) d ((u i)^t) :=
  polynomial_rows_of_detection hu (raised_detection_of_markers hc) hg he

theorem obstruction_of_large_rows (hu : Tendsto u (I : Filter ℕ) atTop)
    (hg : ∀ᶠ i in (I : Filter ℕ), RationalGroup (G i)) (he : ∀ᶠ i in (I : Filter ℕ), EquationsAgree (τ i) d (G i))
    (hn : ¬ ∃ t : ℕ, ∀ᶠ i in (I : Filter ℕ), BoundedRows (G i) d ((u i)^t)) :
    ∃ (w : ℕ → ℕ) (F : ℕ → Frame (Poly.width r d)) (J : ℕ → Finset (Fin (Poly.width r d))),
      Tendsto w (I : Filter ℕ) atTop ∧ Subpower I u w ∧ Subpower I (fun i => (F i).weight) w ∧
        ∀ t M, Nonempty (Obstruction I w (fun i => coefficientAction (τ i) d) F J t M) := by
  have hh : ¬ DetectionAtRaisedScales I u (fun i => coefficientAction (τ i) d) :=
    fun hc => hn (polynomial_rows_of_detection hu hc hg he)
  obtain ⟨w,hw⟩ := not_forall.mp hh
  obtain ⟨hw,hh⟩ := Classical.not_imp.mp hw
  obtain ⟨hs,hh⟩ := Classical.not_imp.mp hh
  have hd : ¬ InvariantDetection I w (fun i => Nat.clog 2 (w i)) (fun i => coefficientAction (τ i) d) :=
    fun he => hh ⟨_,(clog_bounds hw).mono fun _ h => h.1,he⟩
  obtain ⟨F,J,hF,hJ⟩ := obstruction_of_not_detecting hw hd
  exact ⟨w,F,J,hw,hs,hF,hJ⟩

end MatrixRows

end
end ZilberPink.DyadicOrbit
