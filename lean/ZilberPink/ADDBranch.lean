import ZilberPink.ACUIndividual
import ZilberPink.ADDRigidity

/-!
# Punctured branches with nonzero nilpotent logarithm

An escaping end in a rational presentation gives such a
branch also after changing to the integral presentation.
The root parameter need not be chosen continuously.
-/

namespace ZilberPink.Coordinates.LogPair

open PeriodEnds Filter HodgeMinors DomainQuotient Energy.Hermitian Energy.Hermitian.EndCover
open scoped Topology

noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n d : ℕ} {M : ProjectiveModel X n}

structure Branch (V : Variation M d) (x : X) (f : ℂ → X) where
  r : ℝ
  pos : 0 < r
  T : RationalChange d
  loop : T ∈ V.monodromyGroup x
  D : V.LogDisk 0 r f x T
  H : ℂ → Mat d
  lift : D.Lift H
  ne : D.N ≠ 0
  u : ℂ → ℂ
  limits : Tendsto u (𝓝[≠] 0) (𝓝[≠] 0)
  covers : ∀ y, powerDisk 0 r D.m (u y) = y

variable {V : Variation M d} {x : X} {f : ℂ → X} {Γ : Subgroup (RationalChange d)}
    (hs : M.Smooth) (hΓ : V.monodromyGroup x ≤ Γ)

def Branch.frame (A : Branch V x f) (t : ℂ) := A.D.frame (A.u t) (logCoord (A.u t))

theorem Branch.tracked (A : Branch V x f) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), ∃ C : V.hodgeDomain x, C.val.val = A.frame t ∧
      project C = V.hodgePeriodMap hΓ hs (M.point (f t)) := by
  filter_upwards [A.limits.eventually (A.lift.period_branch hs hΓ A.loop),
    A.limits.eventually self_mem_nhdsWithin] with t ht hn
  have he := ht _ (exp_turn_logCoord hn)
  rwa [A.covers] at he

theorem exists_branch (V : Variation M d) (x : X) {r R : ℝ}
    (hf : ∀ t ∈ finiteEnd 0 R, M.HolomorphicCurveAt f t) (hr : 0 < r) (hr' : r < R)
    (hn : ¬ IsOfFinOrder (V.transportChange (ProjectiveModel.holomorphicTurn hf hr hr'))) :
    Nonempty (Branch V x f) := by
  letI := M.pathConnected_points
  let γ := PathConnectedSpace.somePath (M.point (f (around 0 r 0))) (M.point x)
  let δ := (γ.symm.trans (ProjectiveModel.holomorphicTurn hf hr hr')).trans γ
  obtain ⟨D,_,H,h⟩ := V.holomorphicDisk_gradedLift hf hr hr' γ
  have hN : D.N ≠ 0 := by
    intro h₀
    have he : V.transportChange δ ^ D.m = 1 := by
      apply RationalChange.eq_of_left_eq
      rw [RationalChange.pow_l,RationalChange.one_l,← D.peripheral,h₀,neg_zero,NormedSpace.exp_zero]
    have hf : IsOfFinOrder (V.transportChange δ ^ D.m) := by simp [he]
    have ho := (isOfFinOrder_pow.mp hf).resolve_right D.pos.ne'
    simp only [δ,Variation.transportChange_trans_mul,Variation.transportChange_symm,← mul_assoc] at ho
    exact hn (DiskMetric.isOfFinOrder_of_conjugate _ _ ho)
  obtain ⟨u,hu,hu'⟩ := exists_disk_parameter (p := 0) hr D.pos
  exact ⟨⟨r,hr,_,⟨δ,rfl⟩,D,H,h,hN,u,hu,hu'⟩⟩

theorem exists_integral_branch (hl : V.DomainLevel hs x Γ)
    (P : V.IntegralPresentation hs x Γ) {R : ℝ} (hR : 0 < R)
    (hf : ∀ t ∈ finiteEnd 0 R, M.HolomorphicCurveAt f t)
    (he : Escapes (V.hodgePeriodMap hΓ hs ∘ M.point ∘ f)) :
    Nonempty (Branch (P.lattice.variation hs) x f) := by
  apply exists_branch _ _ hf (half_pos hR) (half_lt_self hR)
  intro h
  rw [P.lattice.transportChange] at h
  exact V.infiniteOrder_of_escapes hs hΓ hl hf _ _ he (DiskMetric.isOfFinOrder_of_conjugate _ _ h)

end
end ZilberPink.Coordinates.LogPair
