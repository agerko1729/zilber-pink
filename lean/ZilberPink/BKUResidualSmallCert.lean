import ZilberPink.BKUResidualSmallLoss
import ZilberPink.PairProjectorFinite

/-!
# Simultaneous pair certificates outside a retained sublist

Each pair can contribute at most its directed orbit loss.
On a residual point the required sum is at least two. These
contributions need not be independent.
-/

namespace ZilberPink.Coordinates.PairProjector

open Function Set WeightedVariation GradingProjector PairLoss Classical
noncomputable section
variable {B : ModelObj} {w : ℤ}
local notation "W" => WeightedVariation B.M w

/-- Each strictly positive contribution has a bounded clearing
integer and a projector whose filtered rank drops by at least
that contribution. Only the first summand must be outside K. -/
def OutsideWitness (L K : List W) (Y : Subvariety B.X) (x : B.X) (k : ℤ) (N : ℕ) : Prop :=
  ∃ c : W → W → ℤ, k ≤ ∑ U ∈ L.toFinset \ K.toFinset, ∑ T ∈ L.toFinset, c U T ∧
    ∀ U ∈ L, U ∉ K → ∀ T ∈ L,
      0 ≤ c U T ∧ c U T ≤ directed U T (point x) Y ∧
        (0 < c U T → Cert (M:=B) (U.plus T).V x N ((U.plus T).V.data.a Y - c U T))

def OutsideBound (hb : B.M.StableOverAlgebraics) (L K : List W) (Y : Subvariety B.X) : Prop :=
  ∃ N, ∀ x ∈ (sum L).V.residualDrops hb Y,
    OutsideWitness (B:=B) (w:=w) L K Y x (1 + ((sum L).V.data.a Y - (sum L).V.pointOrbitRank x - sdim (hb.envelope Y))) N

variable {L K : List (WeightedVariation B.M w)} {Y : Subvariety B.X} {x : B.X} {N : ℕ} {k : ℤ}

theorem OutsideWitness.pair (h : OutsideWitness (B:=B) (w:=w) L K Y x k N) (hk : 0 < k) :
    ∃ U ∈ L, U ∉ K ∧ ∃ T ∈ L, 0 < directed U T (point x) Y ∧
      Cert (M:=B) (U.plus T).V x N ((U.plus T).V.data.a Y - 1) := by
  obtain ⟨c,hc,he⟩ := h
  have hp : ∃ U ∈ L, U ∉ K ∧ ∃ T ∈ L, 0 < c U T := by
    by_contra! hn
    have hd : (∑ U ∈ L.toFinset \ K.toFinset, ∑ T ∈ L.toFinset, c U T) ≤ 0 := by
      apply Finset.sum_nonpos
      intro U hu
      obtain ⟨hu,hk⟩ := Finset.mem_sdiff.mp hu
      exact Finset.sum_nonpos fun T ht => hn U (List.mem_toFinset.mp hu)
        (fun h' => hk (List.mem_toFinset.mpr h')) T (List.mem_toFinset.mp ht)
    omega
  obtain ⟨U,hu,hu',T,ht,hp⟩ := hp
  obtain ⟨_,hl,hproj⟩ := he U hu hu' T ht
  exact ⟨U,hu,hu',T,ht,hp.trans_le hl,(hproj hp).mono le_rfl (by omega)⟩

theorem OutsideBound.bound {hb : B.M.StableOverAlgebraics} (h : OutsideBound (w:=w) hb L K Y) :
    Bound (B:=B) L Y ((sum L).V.residualDrops hb Y) := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N,fun x hx => ?_⟩
  have hl := hx.2.1
  obtain ⟨U,hu,_,T,ht,_,hp⟩ := (hN x hx).pair (by omega)
  exact ⟨U,hu,T,ht,hp⟩

/-- For a single enlargement its generic pair projectors give
uniform certificates, even at singular points. -/
theorem outside_of_enlargement (hb : B.M.StableOverAlgebraics) (L K : List W)
    (hk : K ⊆ L) (ha : (sum K).V.ArithmeticSpecials (B:=B)) (Z Y : Subvariety B.X) (hl : Z ≤ Y) :
    ∃ N, ∀ x ∈ (Z : Set B.X), x ∈ (sum L).V.residualDrops hb Y →
      (sum L).V.data.e Z ≤ (sum L).V.pointOrbitRank x →
      OutsideWitness (B:=B) (w:=w) L K Y x
        ((sum K).V.orbitExtensionBound hb Z Y - sdim Z +
          ((sum L).V.data.a Y - (sum L).V.pointOrbitRank x - sdim (hb.envelope Y))) N := by
  choose I hI using fun a : W × W => uniform_cert (B:=B) (a.1.plus a.2).V Z
  obtain ⟨N,hN⟩ := ((L.toFinset.finite_toSet.prod L.toFinset.finite_toSet).image I).bddAbove
  refine ⟨N,fun x hx hres hd => ?_⟩
  obtain ⟨_,hbnd,hs⟩ := residual_enlargement_pairs hb L K hk ha hres hx hl hd
  refine ⟨fun U T => directed U T Z Y, hbnd.trans hs,fun U hu _ T ht => ?_⟩
  have hle : point x ≤ Z := singleton_subset_iff.mpr hx
  refine ⟨directed_nonneg U T hl,directed_anti U T hle,fun _ => ?_⟩
  have hn : I (U,T) ≤ N := hN ⟨(U,T),⟨List.mem_toFinset.mpr hu,List.mem_toFinset.mpr ht⟩,rfl⟩
  have hg := directed_le_pair U T hl
  unfold loss at hg
  exact (hI (U,T) x hx).mono hn (show (U.plus T).V.data.a Z ≤ (U.plus T).V.data.a Y - directed U T Z Y by omega)

theorem OutsideWitness.mono (h : OutsideWitness (B:=B) (w:=w) L K Y x k N) {m : ℤ} (hm : m ≤ k) {N' : ℕ} (hn : N ≤ N') :
    OutsideWitness (B:=B) (w:=w) L K Y x m N' := by
  obtain ⟨c,hc,he⟩ := h
  refine ⟨c,hm.trans hc,fun U hu hk T ht => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := he U hu hk T ht
  exact ⟨h₁,h₂,fun hp => (h₃ hp).mono hn le_rfl⟩

/-- This direction uses finiteness of complex optima only on Y. -/
theorem outside_of_finite (hb : B.M.StableOverAlgebraics) (L K : List W) (hk : K ⊆ L)
    (ha : (sum K).V.ArithmeticSpecials (B:=B)) (Y : Subvariety B.X)
    (hf : (optima (sum L).V.data.e (inside (Y : Set B.X))).Finite) : OutsideBound hb L K Y := by
  let S := optima (sum L).V.data.e (inside (Y : Set B.X))
  letI : Finite S := hf.to_subtype
  choose I hI using fun Z : S => outside_of_enlargement hb L K hk ha Z.val Y Z.property.1
  obtain ⟨N,hN⟩ := Finite.exists_le I
  refine ⟨N,fun x hx => ?_⟩
  have hm := sdim_strictMono B.smooth.1
  obtain ⟨Z,hZ,hxZ,hd⟩ := exists_optimal_above sdim (sum L).V.data.e (inside (Y : Set B.X)) (sdim Y)
    (fun _ hu => hm.monotone hu) (fun _ _ _ _ hv => hm hv)
    (x:=point x) (singleton_subset_iff.mpr hx.1)
  rw [Variation.source_defect_point] at hd
  have ht : x ∈ (Z : Set B.X) := hxZ rfl
  have he := (residual_enlargement_pairs hb L K hk ha hx ht hZ.1 hd).1
  refine (hI ⟨Z,hZ⟩ x ht hx hd).mono ?_ (hN _)
  change 1 + _ ≤ (sum K).V.orbitExtensionBound hb Z Y - sdim Z + _
  unfold Variation.orbitExtensionBound
  omega

end
end ZilberPink.Coordinates.PairProjector
