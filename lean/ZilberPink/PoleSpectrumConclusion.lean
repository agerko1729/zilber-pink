import ZilberPink.PoleSpectrumCases

/-!
# A countable test with finitely many centers per arithmetic closure
-/

namespace ZilberPink.ScottMotion.RealSites.PoleData

open Set Function Coordinates Fuchsian Fuchsian.Infinitesimal
open Equations Equations.Filtered PlaneFlag PathCover
noncomputable section

variable {n r : ℕ}

open AffineLine TubeModel
variable {K : Set (Vec n)} {p : Pattern n r}

theorem Entry.certificate_iff (e : Entry K p) :
    RankCertificate e.P (equation e.V).w ↔ IntegralSpectra (p.sites e.x) (p.system e.x) := by
  rw [e.sites_eq,e.equation_eq]
  let C := equation e.V
  exact (integral_iff_certificate C.realization C.denominator C.normalized).symm

theorem Entry.transfer (e f : Entry K p) :
    RankCertificate e.P (equation e.V).w ↔ RankCertificate f.P (equation f.V).w := by
  rw [e.certificate_iff,f.certificate_iff]
  exact p.integral_iff (e.closure_eq.trans f.closure_eq.symm)

/-- For each arithmetic closure of tuples of real sites, use one
realized center per eligible pattern. The number of these patterns
is finite even when all lattice ranks are included. -/
def Certificates : Prop :=
  ∀ a : AllCases, RankCertificate (select a.2.2).P (equation (select a.2.2).V).w

theorem Certificates.entry (h : Certificates) (e : Entry K p) (hr : r ≤ n) :
    RankCertificate e.P (equation e.V).w := by
  let u : Cases K := ⟨⟨⟨r,Nat.lt_succ_of_le hr⟩,p⟩,⟨e⟩⟩
  let a : AllCases := ⟨n,⟨K,e.x,e.closure_eq⟩,u⟩
  exact ((select u).transfer e).mp (h a)

theorem integral_iff_certificates : IntegralConjugateTraces ↔ Certificates := by
  rw [integral_iff_primitiveCertificates]
  constructor
  · intro h a
    let e := select a.2.2
    exact h e.P _ e.primitive
  rintro h P ⟨r,V⟩ hV
  obtain ⟨n,hr,K,p,e,he⟩ := exists_entry hV
  let g := fun U : Σ Q, Variation (model Q) r => RankCertificate U.1 (equation U.2).w
  change g ⟨P,V⟩
  rw [←he]
  exact h.entry e hr

/-- One can alternatively check spectra at a single tuple per
closure, provided it has exactly the same arithmetic relations.
Only patterns admitting genuine primitive realizations are included. -/
def OneCenter : Prop :=
  ∀ (n : ℕ) (K : Closures n), ∃ x, parameterClosure x = K.val ∧
    ∀ u : Cases K.val, IntegralSpectra (u.val.2.sites x) (u.val.2.system x)

theorem integral_iff_oneCenter : IntegralConjugateTraces ↔ OneCenter := by
  rw [integral_iff_certificates]
  constructor
  · intro h n K
    obtain ⟨x,hx⟩ := K.property
    refine ⟨x,hx,fun u => ?_⟩
    let e := select u
    exact (u.val.2.integral_iff (e.closure_eq.trans hx.symm)).mp (e.certificate_iff.mp (h ⟨n,K,u⟩))
  rintro h ⟨n,K,u⟩
  obtain ⟨x,hx,he⟩ := h n K
  let e := select u
  exact e.certificate_iff.mpr ((u.val.2.integral_iff (hx.trans e.closure_eq.symm)).mp (he u))

theorem analyticZilberPink_iff_rational_of_certificates (h : Certificates) :
    AnalyticZilberPink ↔ RationalPointTest :=
  analyticZilberPink_iff_rational_of_integral_traces (integral_iff_certificates.mpr h)

end
end ZilberPink.ScottMotion.RealSites.PoleData
