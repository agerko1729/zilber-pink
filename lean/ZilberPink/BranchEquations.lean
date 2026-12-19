import ZilberPink.BranchSelection
import ZilberPink.CuspEquationsPowers

/-! # Filling lexicographic upper thresholds across logarithmic boundaries -/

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

open DomainQuotient.BranchMap ComplexGerms

def SelectionEquations (Γ : Subgroup (RationalChange r)) : Prop :=
  ∀ (c : ℕ) (T : Space k d → (Fin c → Mat r) → Prop),
    (∀ B, (∀ i, (B i).det ≠ 0) → ZerosAt {s : Space k d × (Fin c → Mat r) | T s.1 s.2} (0,B)) →
    ∃ A : Set (Space k d), ZerosAt A 0 ∧ ∀ᶠ x in 𝓝 0, divisor x ≠ 0 →
      (P.Select η Γ c T x (lifts x.1) → x ∈ A) ∧ (x ∈ A → ∃ z, down z = x.1 ∧ P.Select η Γ c T x z)

theorem filled_threshold (hh : P.SelectionEquations η Γ)
    (hf : ∀ᶠ x in 𝓝 0, divisor x ≠ 0 → M.AnalyticSource f x) (c j : ℕ) :
    ZerosAt {x | divisor x = 0 ∨ threshold c (V.periodStabilizerCount hΓ (f x))
      ((V.domainBranch hs hΓ hQ hI hD hm hp).SourceOrder j f x)} 0 := by
  obtain ⟨A,hA,ha⟩ := hh (c+1) (fun _ _ => True) (fun _ _ => ⟨∅,by simp,.of_forall (by simp)⟩)
  obtain ⟨B,hB,hb⟩ := hh c (test V.label P.N P.F p j) (zerosAt_test _ P.logs P.unwinds.analytic P.unwinds.det _ _)
  apply descend_powers P.m P.positive
  apply ((ZerosAt.zero (analytic_divisor 0)).union (hA.union hB)).congr
  have ht : Tendsto (raise (d := d) P.m) (𝓝 0) (𝓝 0) := by
    simpa only [raise_zero P.m P.positive] using (analytic_raise P.m (0 : Space k d)).continuousAt.tendsto
  filter_upwards [ha,hb,ht.eventually hf,P.selection_iff hΓ η hs hQ hI hD hm hp c j] with x ha hb hf he
  change divisor x = 0 ∨ x ∈ A ∨ x ∈ B ↔ divisor (raise P.m x) = 0 ∨ _
  have hd := divisor_raise P.m P.positive x
  by_cases hx : divisor x = 0
  · have hh : divisor (raise P.m x) = 0 := not_ne_iff.mp (fun hn => hd.mp hn hx)
    simp only [hx,hh,true_or]
  simp only [hx,hd.mpr hx,false_or]
  specialize he hx (hf (hd.mpr hx))
  refine ⟨?_,fun h => ?_⟩
  · rintro (h | h)
    · obtain ⟨z,hz,ht⟩ := (ha hx).2 h
      exact (he z hz).mp (.inl ht)
    obtain ⟨z,hz,ht⟩ := (hb hx).2 h
    exact (he z hz).mp (.inr ht)
  exact ((he _ (down_lifts (divisor_ne.mp hx))).mpr h).imp (ha hx).1 (hb hx).1

end
end ZilberPink.Coordinates.Variation.PowerCusp
