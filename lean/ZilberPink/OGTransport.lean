import ZilberPink.OGProduct

/-!
# Taylor coefficients in a horizontal marking

For the local connection d + C(z) dz the change of
coordinates from the given frame to the flat one satisfies
T' = T C. We compare two given analytic solutions. The
arithmetic automorphism is used only on scalar coefficients.
-/

namespace ZilberPink.OrbitDescent.Jet

open Filter Matrix
open scoped Topology

variable {r h : ℕ} {σ : ArithmeticAut} {T U C D : Frame r r} {A B : Frame r h}

structure Transport (T C : Frame r r) : Prop where
  entries : AnalyticEntries T
  connection : AnalyticEntries C
  start : T 0 = 1
  equation : ∀ i j, deriv (fun z => T z i j) =ᶠ[𝓝 0] (fun z => (T z * C z) i j)

theorem conjugate_transport (ht : Transport T C) (hu : Transport U D)
    (hc : ConjugateDerivatives σ C D) : ConjugateDerivatives σ T U := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i j
    cases n with
    | zero =>
      simp only [iteratedDeriv_zero, ht.start, hu.start, Matrix.one_apply]
      split <;> simp
    | succ n =>
      rw [iteratedDeriv_succ', iteratedDeriv_succ', (ht.equation i j).iteratedDeriv_eq n,
        (hu.equation i j).iteratedDeriv_eq n]
      exact conjugate_product_order n ht.entries hu.entries ht.connection hu.connection
        (fun m hm => ih m (Nat.lt_succ_of_le hm)) (fun m _ => hc m) i j

theorem conjugate_horizontal (ht : Transport T C) (hu : Transport U D)
    (ha : AnalyticEntries A) (hb : AnalyticEntries B)
    (hc : ConjugateDerivatives σ C D) (hf : ConjugateDerivatives σ A B) :
    ConjugateDerivatives σ (fun z => T z * A z) (fun z => U z * B z) :=
  conjugate_product ht.entries hu.entries ha hb (conjugate_transport ht hu hc) hf

end ZilberPink.OrbitDescent.Jet
