import ZilberPink.PeriodPairWall
import ZilberPink.LiftPairZeros
import ZilberPink.PeriodCornerBranch

/-!
# Equality with the limiting period is an analytic condition off the walls
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

open ArcResolution DomainQuotient ComplexGerms
variable (V : Variation M r) (hs : M.Smooth) (hΓ : V.monodromyGroup z ≤ Γ)
  (hl : V.DomainLevel hs z Γ)
  {b : DomainQuotient Γ (V.hodgeDomain z)} {d k : ℕ}

include hl

open JointCusp PeriodSymmetry HalfplaneProduct JointCusp.Wall
variable (hQ : Γ ≤ isometries (V.Q z)) (hI : ∀ E ∈ Γ, E.integral)
    {f : Vec d → X} {g : Vec (d+1) → X}

include hQ hI

open ProjectiveModel.TorusChart
variable [Nonempty (DomainQuotient Γ (V.hodgeDomain z))]

theorem zerosAt_period_face (hf : ∀ t ∈ PuncturedCube.region d, M.AnalyticSource f t)
    (P : M.TorusChart) (B : Vec d → Vec P.d) (u : Vec (d+1) → Vec P.d)
    (hB : ∀ t ∈ upper d, B (down t) ∈ Metric.ball 0 1)
    (hu : ∀ t ∈ PuncturedCube.region (d+1), M.AnalyticSource (P.f ∘ u) t)
    (ht : ∀ m, 0 < m → ∀ t ∈ upper d, Tendsto (u ∘ wallRay m t) atTop (𝓝[box univ] (B (down t))))
    (hb : ∃ t ∈ upper d, B (down t) ∈ usable (V.chartPeriod hs hΓ) P) :
    ZerosAt {t | t ∉ Resolution.toric d ∨ B t ∈ usable (V.chartPeriod hs hΓ) P ∧
      V.chartPeriod hs hΓ (f t) = value (V.chartPeriod hs hΓ) P (B t)} 0 := by
  letI := V.t2Space_domain hs hΓ hl
  let q := V.chartPeriod hs hΓ
  obtain ⟨t,ht',hb⟩ := hb
  obtain ⟨m,K,e,hm,he,hK,hC⟩ := V.exists_period_wall hs hΓ hl hQ hI hu ht'
    (hb.2.comp (ht 1 Nat.zero_lt_one t ht'))
  obtain ⟨H,j,hj,h,hγ⟩ := V.marked_pencil_at hΓ hQ hf
  apply h.zerosAt_pair hK hj he hQ hI
  intro s hs'
  obtain ⟨C,hc,hh⟩ := hC s hs'
  have hw : MapClusterPt (project C) (𝓝[box univ] (B (down s))) (q ∘ P.f) := by
    apply mapClusterPt_iff_frequently.mpr
    intro A hA
    exact (ht m hm s hs').frequently ((hh.eventually hA).frequently)
  obtain ⟨hv,heq⟩ := limit_eq (hB s hs') (V.chartPeriod_cluster hs hΓ hl P _ (hB _ hs') _ hw)
  change B (down s) ∈ usable q P at hv
  change value q P (B (down s)) = project C at heq
  change (_ ∈ usable q P ∧ q _ = value q P _) ↔ _
  rw [and_iff_right hv,heq,eq_comm,Subtype.ext_iff]
  have hp := (h.marked (s,0) ⟨hs',Metric.mem_ball_self zero_lt_one⟩).1
  change PolarizedQuotient.mk Γ C.val = V.polarizedPeriodMap hΓ _ ↔ _
  rw [← V.transported_polarized_mk hΓ hp (hγ s hs'),PolarizedQuotient.mk_eq_iff]
  simp only [hc,eq_comm]
end
end ZilberPink.Coordinates.Variation
