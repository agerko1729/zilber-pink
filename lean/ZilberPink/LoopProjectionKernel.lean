import ZilberPink.LoopProjectionReturn
import ZilberPink.AffineLoopReturns
import ZilberPink.RiemannArithmeticNormal
import ZilberPink.ZTBasis
import ZilberPink.PeriodCongruenceLoops

/-!
# Killing a prescribed finite quotient on a smooth dominant model
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

open PathCover RiemannCover Path.Homotopic.Quotient

variable [IrreducibleSpace X] {z : X}

theorem AffineLoopRealization.kernel (h : AffineLoopRealization) (hs : M.Smooth)
    (K : Subgroup (M.Loops z)) [K.Normal] (hk : K.index ≠ 0) :
    ∃ (B : ModelObj) (f : B.X → X) (hf : B.M.RegularInCharts M f),
      DenseRange f ∧ ∀ (x : B.X) (γ : Path (B.M.point x) (B.M.point x))
        (δ : Path (M.point z) (M.point (f x))),
        FundamentalGroup.fromPath (mk ((δ.trans (hf.onPath γ)).trans δ.symm)) ∈ K := by
  letI := M.pathConnected_points
  letI : Finite (M.Loops z ⧸ K) := Subgroup.index_ne_zero_iff_finite.mp hk
  let hb := TraceBound.base_hasBasis hs
  let ρ := QuotientGroup.mk' K
  let D := NormalCover.sheets ρ hb
  have ht (x : M.Points) : (NormalCover.projection ρ hb ⁻¹' {x}).Finite := by
    refine (finite_range (fun a : M.Loops z ⧸ K => (⟨x,a⟩ : D.Total))).subset ?_
    rintro ⟨y,a⟩ (rfl : y = x)
    exact ⟨a,rfl⟩
  obtain ⟨B,f,hf,hd,hr⟩ := LoopProjection.dominant_closed h D.covering ht
  refine ⟨B,f,hf,hd,fun x γ δ => ?_⟩
  have hr' : Returns D.covering (mk (hf.onPath γ)) :=
    (returns_iff D.covering _).mpr (hr (B.M.point x) γ)
  let a := FundamentalGroup.fromPath (mk ((δ.trans (hf.onPath γ)).trans δ.symm))
  have he : Returns D.covering a.toPath := by
    change Returns D.covering (mk ((δ.trans (hf.onPath γ)).trans δ.symm))
    rw [mk_trans,mk_trans,mk_symm]
    exact (returns_conjugate_iff _ _ _).mpr hr'
  have ha : ρ a = ρ 1 := (NormalCover.endpoint_eq ρ hb a 1).mp
    ((he _).trans (congrFun D.covering.monodromy_refl _).symm)
  exact (QuotientGroup.eq_one_iff a).mp (ha.trans (map_one ρ))
end
end ZilberPink.Coordinates
