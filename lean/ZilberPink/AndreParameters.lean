import ZilberPink.SchneiderConclusion
import ZilberPink.EllipticFactorDomain
import ZilberPink.PeriodSquarePullback

/-!
# Simultaneous CM divisors for a finite tuple of Legendre parameters
-/

namespace ZilberPink.Legendre.Factors

open Set Coordinates AffineLine PeriodSquare
noncomputable section

variable {I : Type} [Finite I] {S : ModelObj} {W : WeightedVariation S.M 1}
    {f : I → S.X → Space twice} (P : Parameters W (values f))
include P

theorem Parameters.point_zero_iff (x : S.X) :
    W.V.pointOrbitRank x = 0 ↔ ∀ i, values f x i ∈ exceptional := by
  rw [P.rank,Int.natCast_eq_zero,Set.ncard_eq_zero (toFinite _)]
  constructor
  · intro h i
    by_contra hn
    exact Set.notMem_empty _ (h ▸ (show {j | PeriodMatch (values f x i) (values f x j)} ∈
      parameterClasses (values f x) from ⟨i,hn,rfl⟩))
  intro h
  exact eq_empty_iff_forall_notMem.mpr fun _ ⟨i,hi,_⟩ => hi (h i)

theorem Parameters.exists_independent_pair {x : S.X} (hx : 2 ≤ W.V.pointOrbitRank x) :
    ∃ i j, 2 ≤ PeriodSquare.pair.pointOrbitRank (edge f i j x) := by
  by_contra! hn
  have he (i j : I) : values f x i ∈ exceptional ∨ values f x j ∈ exceptional ∨
      PeriodMatch (values f x i) (values f x j) := by
    have hh := hn i j
    rw [pointRank_eq] at hh
    exact (pairRank_le_one_iff ..).mp (show pairRank (coord (edge f i j x).fst) (coord (edge f i j x).snd) ≤ 1 by omega)
  have hs : (parameterClasses (values f x)).ncard ≤ 1 := by
    apply (ncard_le_one (toFinite _)).mpr
    rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
    exact (same_class_iff (periods (values f x)) i j).mpr (((he i j).resolve_left hi).resolve_left hj)
  rw [P.rank] at hx
  omega

variable (hf : ∀ i, S.M.RegularInCharts L (f i))
include hf

theorem Parameters.finite_cm_divisors {Y : Subvariety S.X} (ha : 2 ≤ W.V.data.a Y) :
    {Z : Subvariety S.X | Z ≤ Y ∧ sdim Y ≤ sdim Z + 1 ∧ W.V.data.a Z = 0}.Finite := by
  obtain ⟨x,hx,he⟩ := (W.V.domain_isGreatest Y).1
  obtain ⟨i,j,hij⟩ := P.exists_independent_pair (show 2 ≤ W.V.pointOrbitRank x by omega)
  have hg : S.M.RegularInCharts M (edge f i j) := (hf i).segreMk (hf j)
  let V := PeriodSquare.pair.pullback hg
  have hu : 2 ≤ V.data.a Y := hij.trans ((V.domain_isGreatest Y).2 ⟨x,hx,rfl⟩)
  have hv : V.FiniteOptima := finiteOptima_map hg (fun _ _ hd ha => finite_simultaneous hd ha)
  refine (hv _ Y.isClosed).subset ?_
  rintro Z ⟨hle,hd,hz⟩
  have hz' : V.data.a Z = 0 := by
    obtain ⟨z,hz₁,he⟩ := (V.domain_isGreatest Z).1
    have hh := (W.V.domain_isGreatest Z).2 ⟨z,hz₁,rfl⟩
    have hp : 0 ≤ W.V.pointOrbitRank z := Filtered.rank_nonneg _ _
    have ht := (P.point_zero_iff z).mp (by omega)
    exact he.symm.trans ((rank_zero_iff _).mpr ⟨ht i,ht j⟩)
  refine ⟨hle,fun T hT hlt => ?_⟩
  have ht : T = Y := by
    by_contra hn
    have h₁ := sdim_strictMono S.smooth.1 hlt
    have h₂ := sdim_strictMono S.smooth.1 (lt_of_le_of_ne (show T ≤ Y from hT) hn)
    omega
  subst T
  change V.data.a Z - sdim Z < V.data.a Y - sdim Y
  omega

theorem Parameters.finite_cm_on_curve {Y : Subvariety S.X} (hd : sdim Y ≤ 1) (ha : 2 ≤ W.V.data.a Y) :
    {x ∈ (Y : Set S.X) | ∀ i, values f x i ∈ exceptional}.Finite := by
  letI := S.M.t1
  have h : Function.Injective (point : S.X → _) := fun _ _ he =>
    singleton_injective (congrArg (fun Z : Subvariety S.X => (Z : Set S.X)) he)
  refine ((P.finite_cm_divisors hf ha).preimage h.injOn).subset ?_
  rintro x ⟨hx,hc⟩
  refine ⟨singleton_subset_iff.mpr hx,?_,?_⟩
  · rw [S.point_dim,zero_add]
    exact hd
  rw [W.V.domain_point]
  exact (P.point_zero_iff x).mpr hc

end
end ZilberPink.Legendre.Factors
