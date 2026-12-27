import ZilberPink.HodgeHeight.LinkLift

/-!
# Projector denominators at unchanged orbit increment

On arbitrary subvarieties the generic joint denominator and
the point denominator of one factor suffice. On weak optima
with full first monodromy, any partner certificate lifts at
polynomial cost, independently of the member.
-/

namespace ZilberPink.Coordinates.LinkCost

open Set Matrix EndHodge GradingProjector HodgeSum Dominant HorizontalDimension RationalAdvance
noncomputable section

variable {B : ModelObj} {w : ℤ} (U V : WeightedVariation B.M w)
local notation "W" => WeightedVariation.V (U.plus V)

private theorem two_constraints :
    ∃ C e : ℕ, ∀ (x : B.X) (N : ℕ), 1 ≤ N → lieDenominator (B := B) V.V (point x) ≤ N →
      ∀ L : Submodule ℂ (Mat (U.r+V.r)), BoundedLie (W).weight (W).label ((W).Q x) ((W).H x x) L N →
        L ⊓ rightSpace U V x ≤ (W).pointLieSpace x ⊔ parabolicSpace (W).label ((W).H x x) →
        lieDenominator (B := B) (W) (point x) ≤ C*N^e := by
  obtain ⟨C,e,hC⟩ := denominator_of_intersection (B := B) (W) 2
  refine ⟨C,e,fun x N hn hb L hl hi => ?_⟩
  let T : Fin 2 → Submodule ℂ (Mat (U.r+V.r)) := ![L,rightSpace U V x]
  apply hC x N hn T
  · intro i
    fin_cases i
    · exact hl
    exact bounded_right U V x hb
  exact (le_inf (iInf_le T 0) (iInf_le T 1)).trans hi

/-- On an arbitrary subvariety its joint denominator and the second point
denominator control the joint point denominator at unchanged increment. -/
theorem denominator_of_increment :
    ∃ C e : ℕ, ∀ (Z : Subvariety B.X) (x : B.X), x ∈ (Z : Set B.X) →
      (W).pointOrbitRank x - V.V.pointOrbitRank x = (W).data.a Z - V.V.data.a Z →
      ∀ N : ℕ, 1 ≤ N → lieDenominator (B := B) (W) Z ≤ N → lieDenominator (B := B) V.V (point x) ≤ N →
        lieDenominator (B := B) (W) (point x) ≤ C*N^e := by
  obtain ⟨C,e,hC⟩ := two_constraints U V
  refine ⟨C,e,fun Z x hx he N hn ha hb => ?_⟩
  let S := AnchorSpread.piece B Z
  obtain ⟨t,hy,hm,hd,hk⟩ := kernel_mod U V S hx he
  let y := S.val t
  let J := (U.plus V).V
  let H := J.markedGroup_rational (J.covers y)
  have hZ : y ∈ (Z : Set B.X) := (S.range_val.le (mem_range_self t)).2
  let Q := J.gradingProjector y
  obtain ⟨d,hd',hi,hN⟩ := (least_at_max J hZ (J.group_of_max_orbit_smooth B.smooth hZ hm) Q).1
  obtain ⟨L,hl,hs⟩ := marked_constraints U V hy hd hk H le_rfl
    (fun _ hA _ hX => H.commutator_mem_lie hX hA) hd' ⟨Q,hi⟩ (hN.le.trans ha)
  exact hC x N hn hb L hl hs

private theorem weak_constraints {Z : Subvariety B.X} (hZ : U.V.RestrictedFull (B := B) Z)
    {x : B.X} (hx : x ∈ (Z : Set B.X))
    (he : (W).pointOrbitRank x - V.V.pointOrbitRank x = (W).data.a Z - V.V.data.a Z)
    {d : ℤ} (hn : d ≠ 0)
    (hc : ∀ t : (AnchorSpread.piece B Z).B.X,
      let J := (W).pullback (AnchorSpread.piece B Z).regular
      d ∈ clears J t (normalSpace (mon J t)))
    {N : ℕ} (hN : d.natAbs ≤ N) :
    ∃ L : Submodule ℂ (Mat (U.r+V.r)),
      BoundedLie (W).weight (W).label ((W).Q x) ((W).H x x) L N ∧
      L ⊓ rightSpace U V x ≤ (W).pointLieSpace x ⊔ parabolicSpace (W).label ((W).H x x) := by
  let S := AnchorSpread.piece B Z
  let L := WeightedVariation.pullback S.regular U
  let R := WeightedVariation.pullback S.regular V
  let J := (L.plus R).V
  obtain ⟨t,hy,hm,hd,hk⟩ := kernel_mod U V S hx he
  have ht : J.pointOrbitRank t = J.data.a (whole S.B.X) := by
    have h := ((W).pullback_ranks S.regular B.smooth (whole S.B.X)).2
    rw [S.image_of_whole] at h
    exact hm.trans h.symm
  have hG : gen J t = J.pointLieSpace t :=
    gen_eq (B := S.B) J t (J.group_of_max_orbit_smooth S.B.smooth (mem_univ _) ht)
  have hf := (U.V.restrictedFull_iff S.regular S.image_of_whole t).mp hZ
  let H := rational_normalizer (GradingLie.rational_lie (J.rational_algebraicMonodromy t))
  have hH : normalSpace (mon J t) = lieSpace H :=
    normal_eq (GradingLie.rational_lie (J.rational_algebraicMonodromy t))
  have hle : J.pointLieSpace t ≤ lieSpace H := by
    rw [← hG,← hH]
    exact generic_normal J t
  have hh : ∀ A : Mat L.r, block A (0 : Mat R.r) ∈ lieSpace H → ∀ T : Mat (L.r+R.r), T ∈ J.pointLieSpace t →
      T*block A (0 : Mat R.r)-block A (0 : Mat R.r)*T ∈ J.pointLieSpace t := by
    rw [← hG,← hH]
    exact left_bracket L R t hf
  have hcl : d ∈ clears J t (lieSpace H) := by rw [← hH];exact hc t
  exact marked_constraints U V hy hd hk H hle hh hn hcl hN

theorem cert_on_weak {S : Set B.X} (hS : IsClosed S) :
    ∃ C e : ℕ, ∀ Z ∈ optima (weakDefect (B := B) (W)) (inside S),
      U.V.RestrictedFull (B := B) Z →
      ∀ x ∈ (Z : Set B.X),
        (W).pointOrbitRank x - V.V.pointOrbitRank x = (W).data.a Z - V.V.data.a Z →
        ∀ N s, Cert (M := B) V.V x N s →
        Cert (M := B) (W) x (C*(1+N)^e) (s + (W).pointOrbitRank x - V.V.pointOrbitRank x) := by
  obtain ⟨d,hd,h⟩ := uniform_normal (B := B) (W) hS
  obtain ⟨C,e,hC⟩ := lift_cert U V
  refine ⟨C*(1+d.natAbs)^e,e,fun Z hZ hf x hx he M s hs => ?_⟩
  let A := AnchorSpread.piece B Z
  have hb := h A.B A.regular (A.image_of_whole.symm ▸ hZ)
  let N := (1+d.natAbs)*(1+M)
  have hN : 1 + d.natAbs + M ≤ N := by unfold N;rw [add_mul,one_mul,mul_add,mul_one];omega
  obtain ⟨L,hl,hi⟩ := weak_constraints U V hf hx he hd hb (show d.natAbs ≤ N by omega)
  have hcost := hC x N (by omega) L hl hi s (hs.mono (show M ≤ N by omega) le_rfl)
  rw [show N = (1+d.natAbs)*(1+M) from rfl,mul_pow,←mul_assoc] at hcost
  exact hcost

theorem denominator_of_lift (C e : ℕ) :
    ∃ D k : ℕ, ∀ x : B.X,
      (∀ N s, Cert (M := B) V.V x N s →
        Cert (M := B) (W) x (C*(1+N)^e) (s + (W).pointOrbitRank x - V.V.pointOrbitRank x)) →
      lieDenominator (B := B) (W) (point x) ≤ D*(1+lieDenominator (B := B) V.V (point x))^k := by
  obtain ⟨D,k,h⟩ := lieDenominator_of_exact_cert (M := B) (W)
  refine ⟨D*C^k,e*k,fun x hx => ?_⟩
  let M := lieDenominator (B := B) V.V (point x)
  let g := V.V.markedGroup_rational (V.V.covers x)
  let P := V.V.gradingProjector x
  obtain ⟨d,hd,hi,hn⟩ := (point_least (B := B) V.V x P).1
  have hv : Cert (M := B) V.V x M (V.V.pointOrbitRank x) :=
    ⟨V.V.pointLieSpace x,P,GradingLie.rational_lie g,GradingLie.closed_lie g,
      grade_mem_lie _ _ _ (V.V.polarized x x (V.V.covers x)).basis,le_rfl,d,hd,hn.le,hi⟩
  have hc := hx M _ hv
  rw [add_sub_cancel_left] at hc
  have hm := (W).group_of_max_orbit_smooth B.smooth (Y := point x) (mem_singleton x) ((W).domain_point x).symm
  exact (h (mem_singleton x) hm hc).trans_eq (by rw [mul_pow,pow_mul,mul_assoc])

theorem denominator_on_weak {S : Set B.X} (hS : IsClosed S) :
    ∃ C e : ℕ, ∀ Z ∈ optima (weakDefect (B := B) (W)) (inside S),
      U.V.RestrictedFull (B := B) Z →
      ∀ x ∈ (Z : Set B.X),
        (W).pointOrbitRank x - V.V.pointOrbitRank x = (W).data.a Z - V.V.data.a Z →
        lieDenominator (B := B) (W) (point x) ≤ C*(1+lieDenominator (B := B) V.V (point x))^e := by
  obtain ⟨C,e,h⟩ := cert_on_weak U V hS
  obtain ⟨D,k,hD⟩ := denominator_of_lift U V C e
  exact ⟨D,k,fun Z hZ hf x hx he => hD x (h Z hZ hf x hx he)⟩

end
end ZilberPink.Coordinates.LinkCost
