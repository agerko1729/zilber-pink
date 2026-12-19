import ZilberPink.BranchTransport
import ZilberPink.BranchEnumerate
import ZilberPink.BranchThreshold

/-! # Counting stabilizer elements and testing the order on strata of exact cardinality -/

namespace ZilberPink.Coordinates.Variation.PowerCusp

open Set Filter JointCusp BranchProbe PolarizedQuotient
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n k d c r p : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {f : Space k d → X} (P : V.PowerCusp f)
    {b : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup b ≤ Γ)
    (η : Path (M.point P.center) (M.point b))

variable (hs : M.Smooth)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q b) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q b) v u)
    (hI : ∀ e ∈ Γ, e.integral)
    {D : Set (polarizedFrames V.weight V.label (V.Q b))} [LocallyCompactSpace (DomainQuotient Γ D)]
    (hD : DomainQuotient.LocallySaturated Γ D)
    (hm : ∀ t : M.Points, V.polarizedPeriodMap hΓ t ∈ PolarizedQuotient.mk Γ '' D)
    (hp : p = (V.data.p (whole X)).toNat)

open DomainQuotient.BranchMap

def Select (Γ : Subgroup (RationalChange r)) (c : ℕ) (T : Space k d → (Fin c → Mat r) → Prop)
    (x : Space k d) (z : Vec k) : Prop :=
  ∃ e : Fin c → RationalChange r, P.Matches η (P.H (z,x.2)) Γ e ∧
    T x (fun i => action P.N (-z) * (e i).l * action P.N z)

theorem selection_iff (c j : ℕ) : ∀ᶠ x in 𝓝 (0:Space k d), divisor x ≠ 0 → M.AnalyticSource f (raise P.m x) →
    ∀ z, down z = x.1 →
    (P.Select η Γ (c+1) (fun _ _ => True) x z ∨ P.Select η Γ c (test V.label P.N P.F p j) x z ↔
      threshold c (V.periodStabilizerCount hΓ (f (raise P.m x)))
        ((V.domainBranch hs hΓ hQ hI hD hm hp).SourceOrder j f (raise P.m x))) := by
  filter_upwards [P.at_reference hΓ η,P.test_iff (c := c) hΓ η hs hQ hI hD hm hp j] with x hx ht hd hf z hz
  obtain ⟨C,hC,hq,he⟩ := hx z hz
  letI := finite_flagStabilizer hQ hI C
  rw [V.periodStabilizerCount_eq hΓ C hq]
  have hu := ht hd hf z hz C hC hq
  by_cases hb : c+1 ≤ Nat.card (flagStabilizer Γ C)
  · obtain ⟨e,he⟩ := P.matches_of_le η _ C he hb
    exact iff_of_true (.inl ⟨e,he,True.intro⟩) (.inl hb)
  constructor
  · rintro (⟨e,h,_⟩ | ⟨e,h,hh⟩)
    · exact (hb (P.enumerate_matches η _ C he h).1).elim
    obtain ⟨hl,hj⟩ := P.enumerate_matches η _ C he h
    obtain ⟨J,hJ⟩ := hj (by omega)
    exact .inr ⟨hl,(hu J e hJ).mpr hh⟩
  rintro (h | ⟨h,hh⟩)
  · exact (hb h).elim
  obtain ⟨e,he'⟩ := P.matches_of_le η _ C he h
  obtain ⟨J,hJ⟩ := (P.enumerate_matches η _ C he he').2 (by omega)
  exact .inr ⟨e,he',(hu J e hJ).mp hh⟩

end
end ZilberPink.Coordinates.Variation.PowerCusp
