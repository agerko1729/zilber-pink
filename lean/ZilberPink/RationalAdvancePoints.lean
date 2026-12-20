import ZilberPink.RationalAdvanceWitness
import ZilberPink.ComparisonTracePoints

/-!
# Denominator bits at single arithmetic points

The point height of a generic reference marking can be measured by
the denominator of a single orthogonal projection in the native fiber.
The price is a constant multiple and an additive logarithmic term.
-/

namespace ZilberPink.Coordinates.RationalAdvance

open Matrix Set Function Filter GradingProjector
open scoped Topology
noncomputable section

open EndHodge
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

def PointDenominatorBits (A : Set B.X) : Prop :=
  ∃ H : ℕ → ℕ, Subpower atTop H id ∧ ∀ᶠ k : ℕ in atTop, ∀ x ∈ A,
    B.M.pointsOf (fun _ => x) 0 ∈ B.M.chartBounded k →
    ∃ (P : Projector (form (V.Q x)) (subspace (V.pointLieSpace x))) (d : ℤ),
      d ≠ 0 ∧ FixedSpan.Integral ((d:ℂ) • P.val) ∧ d.natAbs ≤ 2^H k

theorem singleton_le_iff (x : B.X) (n : ℕ) :
    lieDenominator V (B.M.pointsOf (fun _ => x) 0) ≤ n ↔
      ∃ (P : Projector (form (V.Q x)) (subspace (V.pointLieSpace x))) (d : ℤ),
        d ≠ 0 ∧ FixedSpan.Integral ((d:ℂ) • P.val) ∧ d.natAbs ≤ n := by
  constructor
  · intro h
    obtain ⟨y,hy,_,P,d,hd,hi,he⟩ := lieDenominator_spec V (B.M.pointsOf (fun _ => x) 0)
    have heq : y = x := mem_singleton_iff.mp hy
    subst y
    exact ⟨P,d,hd,hi,he.le.trans h⟩
  rintro ⟨P,d,hd,hi,he⟩
  exact (lieDenominator_le V ⟨x,mem_singleton x,Legendre.CM.maximal_at_singleton V x,P,d,hd,hi,rfl⟩).trans he

theorem PointDenominatorBits.witnesses {A : Set B.X} (h : PointDenominatorBits V A) :
    DenominatorWitnesses V A := by
  obtain ⟨H,hH,hb⟩ := h
  refine ⟨H,hH,?_⟩
  filter_upwards [hb] with k hk Y hY _ x hx hp
  let Z := B.M.pointsOf (fun _ => x) 0
  exact ⟨Z,mem_singleton x,V.domain_mono (show Z ≤ Y from singleton_subset_iff.mpr hx),
    (singleton_le_iff V x _).mpr (hk x (hY.1.1 hx) hp)⟩

theorem markedPointBits_iff (hM : B.M.StableOverAlgebraics) (A : Set B.X) :
    V.MarkedPointBits A ↔ PointDenominatorBits V A := by
  constructor
  · rintro ⟨z,H,hH,hb⟩
    obtain ⟨c,hc⟩ := V.intrinsicHeight_le_mark B.smooth z
    obtain ⟨N,hN⟩ := denominator_bound V hM
    refine ⟨_,log_growth ((subpower_const tendsto_id c).add tendsto_id hH) N,?_⟩
    filter_upwards [hb] with k hk x hx hp
    let Z := B.M.pointsOf (fun _ => x) 0
    obtain ⟨t,ht⟩ := hk x hx hp
    have he := hM.defined_of_chartBounded hp
    have hcost := (B.M.chartCost_le_iff he _).mpr hp
    have hi : V.intrinsicHeight Z ≤ 2^(c+H k) := by
      rw [pow_add]
      exact (hc Z t).trans (Nat.mul_le_mul Nat.lt_two_pow_self.le ht)
    exact (singleton_le_iff V x _).mp ((hN Z he).trans (more_bits hcost hi _))
  rintro ⟨H,hH,hb⟩
  let z : B.X := Classical.choice inferInstance
  obtain ⟨d,hd⟩ := V.exists_path_of_intrinsic_height B.smooth hM z
  obtain ⟨N,hN⟩ := height_of_site V hM
  refine ⟨z,_,log_growth hH (d+N),?_⟩
  filter_upwards [hb] with k hk x hx Z hp
  have he := hM.defined_of_chartBounded hp
  have hcost := (B.M.chartCost_le_iff he _).mpr hp
  have hD := (singleton_le_iff V x _).mpr (hk x hx hp)
  have hm := Legendre.CM.maximal_at_singleton V x
  obtain ⟨γ,hγ⟩ := hd Z he x (mem_singleton x) hm
  let t : V.GenericMark z Z := ⟨x,mem_singleton x,hm,V.transportChange γ,V.transportChange_integral γ,V.transportChange_isometry γ⟩
  refine ⟨t,hγ.trans ?_⟩
  refine le_trans ?_ (more_bits hcost hD (d+N))
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_add_right ..) d) (hN Z Z le_rfl he)


end
end ZilberPink.Coordinates.RationalAdvance
