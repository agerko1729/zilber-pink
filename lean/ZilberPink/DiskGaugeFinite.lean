import ZilberPink.DiskGaugeTrajectories
import ZilberPink.DiskGaugeDefects

/-!
# A uniform finite test of local filtered Lie isomorphism
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FilteredLine

variable {P : Finset ℂ} {r : ℕ} {a : Fin r → ℤ} {A B C : Data r} {F G : ℂ → Mat r}

open DiskFlow Metric
variable {x z : ℂ} {M N : Mat r} {S : Set ℂ}

open DifferentialTests

def Fits (P : Finset ℂ) (e : Option (Fin r) → ℕ) (n : ℕ) (A : Data r) :=
  ∃ c : Coeffs r n → ℂ, ∀ i z, z ∉ P → A i z = family P e c i z

theorem Fits.regular {e : Option (Fin r) → ℕ} {n : ℕ} (h : Fits P e n A) : RationalInParameter P A := by
  obtain ⟨c,hc⟩ := h
  intro i
  obtain ⟨d,q,hq⟩ := family_regular P e c i
  exact ⟨d,q,fun z hz => by rw [hc _ _ hz];exact hq z hz⟩

theorem Fits.acted {e : Option (Fin r) → ℕ} {n : ℕ} (h : Fits P e n A)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (σ : ArithmeticAut) : Fits P e n (act A σ) := by
  obtain ⟨c,hc⟩ := h
  refine ⟨σ ∘ c,fun i z hz => ?_⟩
  rw [← conjugate_family P e c hp,act,conjugate,conjugate,hc i _ (off_arithmetic hp σ.symm hz)]

/-- One finite list works simultaneously for both variable systems,
for all comparison matrices, and for every field conjugate in this
same coefficient format. -/
theorem finite_jet_iff (a : Fin r → ℤ) (hx : x ∉ P) (e : Option (Fin r) → ℕ) (n : ℕ) :
    ∃ T, ∀ A B, Fits P e n A → Fits P e n B →
      (JetTest a A B x T ↔ ∃ M, Germ a A B x M) := by
  let f := fun q (y : Trajectory P r n e x) =>
    defects a (y.system true) (y.system false) (y.gauge true) (y.gauge false) q
  have hq (q) : Generated Trajectory.state x (f q) :=
    gen_defects a (Trajectory.data hx true) (Trajectory.data hx false)
      (Trajectory.mat true) (Trajectory.mat false) q
  obtain ⟨T,hT⟩ := (Trajectory.stable hx).finite_test hq
  refine ⟨T,fun A B ha hb => ⟨?_,fun ⟨_,h⟩ => h.test _⟩⟩
  rintro ⟨F,G,hh,hk⟩
  have hA := ha.regular
  have hB := hb.regular
  obtain ⟨c,hc⟩ := ha
  obtain ⟨d,hd⟩ := hb
  let y : Trajectory P r n e x :=
    { system := fun b => cond b A B
      c := fun b => cond b c d
      gauge := fun b => cond b F G
      eval := by rintro (_|_);exact hd;exact hc
      equation := by rintro (_|_);exact hh.mono fun _ h => h.2;exact hh.mono fun _ h => h.1 }
  exact ⟨F x,germ_of_defects (fun i => hA.analytic i hx) (fun i => hB.analytic i hx) hh (hT y hk)⟩

end FilteredLine
end
end ZilberPink.Fuchsian
