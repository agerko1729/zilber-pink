import ZilberPink.Monodromy.IdealCharacters
import ZilberPink.Monodromy.ParabolicCharacters
import ZilberPink.Monodromy.Transvections
import ZilberPink.SpinDimensionSupported

/-!
# Three peripheral places per monodromy ideal

Work on a punctured complex line. On a small simple ideal a unipotent
meridian circuit with at most three nontrivial returns forces rationality.
Different ideals may use different triples.
-/

namespace ZilberPink.Fuchsian.FrickeIdeal
open Matrix Coordinates Module Set
noncomputable section
variable {A : ModelObj} {r : ℕ} {V : Variation A.M r} {z : A.X} (D : V.MonodromySplit A.smooth z)
    {G : Type} [Group G] (ρ : G →* RationalChange D.s) (he : ρ.range = D.moving.variation.monodromyGroup z)
    (J : LieIdeal ℂ (D.movingLie ℂ))

private theorem permutes {r s : ℕ} (σ : ℂ ≃+* ℂ) (T : Matrix (Fin r) (Fin s) ℂ) (u : Vec s) :
    σ ∘ T.mulVec u = (T.map σ).mulVec (σ ∘ u) :=
  funext fun _ => σ.toRingHom.map_mulVec _ _ _

private theorem cancel {n : ℕ} (σ : ℂ ≃+* ℂ) (u : Vec n) : σ.symm ∘ (σ ∘ u) = u :=
  funext fun _ => σ.symm_apply_apply _

private theorem pull_dimension (σ : ℂ ≃+* ℂ) :
    finrank ℂ (D.idealCoordinates (D.pullIdeal J σ)) = finrank ℂ (D.idealCoordinates J) := by
  obtain ⟨E, hE⟩ := ComplexEmbedding.exists_space (D.idealCoordinates J)
  let F := E.map σ.symm
  have h : D.idealCoordinates (D.pullIdeal J σ) = F.space := by
    ext u
    rw [D.mem_pullIdeal]
    nth_rw 1 [←hE]
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨σ.symm ∘ v, ?_⟩
      change (E.A.map σ.symm).mulVec _ = u
      rw [←permutes, show E.A.mulVec v = σ ∘ u from hv, cancel]
    rintro ⟨v, rfl⟩
    refine ⟨σ ∘ v, ?_⟩
    change E.A.mulVec (σ ∘ v) = σ ∘ (F.A.mulVec v)
    rw [permutes, show F.A.map σ = E.A by ext; exact σ.apply_symm_apply _]
  have hi : Function.Injective F.A.mulVecLin := F.leftInverse.injective
  rw [h, ComplexEmbedding.space, LinearMap.finrank_range_of_inj hi, finrank_pi, Fintype.card_fin]

variable {n : ℕ} {a : Fin n → G} (c : Scott.Circuit a)

include he c in
/-- Ternary characters with the same three possible nonidentity letters coincide.
The Killing pairing detects the underlying ideals. -/
theorem le_of_support (K : LieIdeal ℂ (D.movingLie ℂ)) (hj : IsAtom J)
    (hJ : CharacterFrame D ρ J) (hK : CharacterFrame D ρ K) (hd : finrank ℂ (D.idealCoordinates J) = 3)
    (b : Fin n → ℕ) (hb : ∑ i, b i ≤ 3)
    (h : ∀ i, ((∀ v ∈ D.idealCoordinates J, (ρ (a i)).l.mulVec v = v) ∧
      (∀ v ∈ D.idealCoordinates K, (ρ (a i)).l.mulVec v = v)) ∨
      (0 < b i ∧ IsNilpotent ((ρ (a i)).l-1))) : J ≤ K := by
  apply CharacterFrame.le_of_trace he hJ hK hj hd
  refine c.ternary_trace hJ.τ hK.τ hJ.ortho hK.ortho hJ.varies hK.varies b hb ?_
  intro i
  rcases h i with ⟨p, q⟩ | ⟨p, q⟩
  · exact .inl ⟨hJ.one _ p, hK.one _ q⟩
  exact .inr ⟨p, hJ.unipotent q, hK.unipotent q⟩

include he c in
theorem defined_of_support (hj : IsAtom J) (hd : finrank ℂ (D.idealCoordinates J) = 3)
    (hi : ∀ g : G, MapsTo (ρ g).l.mulVec (D.idealCoordinates J) (D.idealCoordinates J))
    (b : Fin n → ℕ) (hb : ∑ i, b i ≤ 3)
    (h : ∀ i, (∀ v ∈ D.idealCoordinates J, (ρ (a i)).l.mulVec v = v) ∨
      (0 < b i ∧ IsNilpotent ((ρ (a i)).l-1))) : SpinSquare.Permuted.Defined (D.idealCoordinates J) := by
  obtain ⟨E⟩ := exists_characterFrame D ρ he J hi hd
  intro σ u hu
  let K := D.pullIdeal J σ
  have hx g v : σ ∘ (ρ g).l.mulVec v = (ρ g).l.mulVec (σ ∘ v) := by
    rw [permutes, RationalChange.map_l_aut]
  have hk (g) : MapsTo (ρ g).l.mulVec (D.idealCoordinates K) (D.idealCoordinates K) := by
    intro v hv
    apply (D.mem_pullIdeal J σ _).mpr
    rw [hx]
    exact hi g ((D.mem_pullIdeal J σ v).mp hv)
  obtain ⟨F⟩ := exists_characterFrame D ρ he K hk ((pull_dimension D J σ).trans hd)
  apply (D.mem_pullIdeal J σ u).mp
  suffices e : J ≤ K from e hu
  apply le_of_support D ρ he J c K hj E F hd b hb
  intro i
  rcases h i with h | h
  · refine .inl ⟨h, fun v hv => ?_⟩
    have e := (hx (a i) v).trans (h _ ((D.mem_pullIdeal J σ v).mp hv))
    exact funext fun j => σ.injective (congrFun e j)
  exact .inr h

end
end ZilberPink.Fuchsian.FrickeIdeal

/-!
## Small simple factors with at most three active meridians each
-/

namespace ZilberPink.Coordinates.AffineLine
open Matrix Module Set RiemannCover.Inertia Fuchsian.FrickeIdeal Fuchsian.SpinSquare
open ZilberPink.Coordinates.Transvection (simple_dim_three)
noncomputable section
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {z : Space P}
    (D : V.MonodromySplit (smooth P) z) {n : ℕ} (c : MeridianCircuit (planePoint z) n)

local notation "ρ" => D.moving.variation.loopChange z

/-- The support is counted on each complex atom separately. Infinity
is one of the places in a meridian circuit. -/
def ThreePerIdeal : Prop :=
  ∀ J : LieIdeal ℂ (D.movingLie ℂ), IsAtom J →
    finrank ℂ (D.idealCoordinates J) ≤ 7 ∧ ∃ S : Finset (Fin n), S.card ≤ 3 ∧
      ∀ i ∉ S, ∀ v ∈ D.idealCoordinates J, (ρ (circuitLoop c i)).l.mulVec v = v

private theorem moving_range : (ρ).range = D.moving.variation.monodromyGroup z := by
  rw [MonoidHom.range_eq_map, Variation.loopChange_top]

private theorem neat_circuit (hn : NeatLevel (D.moving.variation.monodromyGroup z)) (i : Fin n) :
    IsNilpotent ((ρ (circuitLoop c i)).l - 1) := by
  obtain ⟨m, hm, ht⟩ := quasiUnipotent_meridian D.moving.variation (circuitLoop_meridian c i)
  exact hn.unipotent (moving_range D ▸ ⟨circuitLoop c i, rfl⟩) hm ⟨D.s, ht⟩

def UnipotentOnCircuit : Prop := ∀ i, IsNilpotent ((ρ (circuitLoop c i)).l - 1)

theorem UnipotentOnCircuit.generates (h : UnipotentOnCircuit D c) :
    D.moving.variation.UnipotentGenerators z := by
  obtain ⟨k, _⟩ : none ∈ Set.range c.place := by rw [c.places]; exact Set.mem_insert _ _
  refine ⟨_, D.moving.variation.closure_meridians_except c k, ?_⟩
  rintro _ ⟨i, _, rfl⟩
  exact h i

theorem ternary_of_three_per_ideal (hn : UnipotentOnCircuit D c)
    (h : ThreePerIdeal D c) : Dimension.TernaryIdeals (A := LineProduct.base P) D := by
  classical
  intro J hj
  obtain ⟨hd, S, hs, hS⟩ := h J hj
  have hJ := simple_dim_three (A := LineProduct.base P) D J hj hd
  let b := fun i => if i ∈ S then 1 else 0
  have hb : ∑ i, b i ≤ 3 := by simpa [b] using hs
  refine ⟨hJ, defined_of_support (A := LineProduct.base P) D ρ (moving_range D) J (modelCircuit c) hj hJ
    (fun g => D.preserves_ideal_of_unipotent_generators J hj (hn.generates D c) _ (moving_range D ▸ ⟨g, rfl⟩)) b hb ?_⟩
  intro i
  by_cases hi : i ∈ S
  · exact .inr ⟨by simp [b, hi], hn i⟩
  exact .inl (hS i hi)

theorem ThreePerIdeal.finite (h : ThreePerIdeal D c) (hu : UnipotentOnCircuit D c) : V.FiniteOptima := by
  have ht := ternary_of_three_per_ideal D c hu h
  exact (V.pullbackZilberPink_iff (A := LineProduct.base P)).mp
    (ht.pullback_of_line (hu.generates D c) (model P).regular_id Function.surjective_id)

/-- With at most three peripheral places in total there cannot be two
different ternary complex simple ideals, even in the presence of larger ideals. -/
theorem unique_neat_ternary (hn : NeatLevel (D.moving.variation.monodromyGroup z)) (hp : P.card ≤ 2)
    (I J : LieIdeal ℂ (D.movingLie ℂ)) (hi : IsAtom I) (hj : IsAtom J)
    (hI : finrank ℂ (D.idealCoordinates I) = 3) (hJ : finrank ℂ (D.idealCoordinates J) = 3) :
    I = J := by
  obtain ⟨c⟩ := Scott.exists_meridianCircuit (planePoint z)
  have ha (K : LieIdeal ℂ (D.movingLie ℂ)) (hk : IsAtom K) :=
    exists_characterFrame D ρ (moving_range D) K
      (fun g => D.preserves_ideal_of_neat K hk hn _ (moving_range D ▸ ⟨g, rfl⟩))
  obtain ⟨E⟩ := ha I hi hI
  obtain ⟨F⟩ := ha J hj hJ
  apply (hj.le_iff_eq hi.ne_bot).mp
  exact le_of_support (A := LineProduct.base P) D ρ (moving_range D) I (modelCircuit c) J hi E F hI
    (fun _ => 1) (by simp; omega) (fun i => .inr ⟨Nat.zero_lt_one, neat_circuit D c hn i⟩)

/-- With at most two finite punctures and all atoms small, the
monodromy Lie dimension itself is at most three. -/
theorem dimension_three_places (hn : NeatLevel (D.moving.variation.monodromyGroup z)) (hp : P.card ≤ 2)
    (hs : ∀ J : LieIdeal ℂ (D.movingLie ℂ), IsAtom J → finrank ℂ (D.idealCoordinates J) ≤ 7) :
    V.monodromyDimension z ≤ 3 := by
  obtain ⟨k, J, hj, he, _⟩ := ideal_decomposition D
  have hd (i) := simple_dim_three (A := LineProduct.base P) D (J i) (hj i) (hs _ (hj i))
  have h : finrank ℂ (⊤ : Submodule ℂ (Vec D.s)) ≤ 3 := by
    cases k with
    | zero => rw [← he, iSup_of_empty, finrank_bot]; decide
    | succ k =>
      have hu (i) := unique_neat_ternary D hn hp _ _ (hj i) (hj 0) (hd i) (hd 0)
      have ht : (⊤ : Submodule ℂ (Vec D.s)) ≤ D.idealCoordinates (J 0) := by
        rw [← he]
        exact iSup_le (fun i => by rw [hu i])
      exact (Submodule.finrank_mono ht).trans (hd 0).le
  rwa [finrank_top, finrank_pi, Fintype.card_fin, D.rank_eq] at h

end
end ZilberPink.Coordinates.AffineLine

namespace ZilberPink.Coordinates.BKU
open Set AffineLine DomainQuotient RiemannCover.Inertia

/-- The level conditions are those of the proper-map conjecture. Different
complex simple ideals may be active at different triples of places. -/
theorem neat_three_per_ideal {P : Finset ℂ} {r : ℕ} (S : StalkVariation (model P) r) (z : Space P)
    (Γ : Subgroup (RationalChange r)) (hg : S.atlas.monodromyGroup z ≤ Γ)
    (hi : Γ ≤ S.atlas.integralIdentityGroup (smooth P) z)
    (hf : Γ.relIndex (S.atlas.integralGenericGroup (smooth P) z) ≠ 0) (hn : NeatLevel Γ)
    (hp : IsProperMap (S.atlas.hodgePeriodMap hg (smooth P)))
    (D : S.atlas.MonodromySplit (smooth P) z) {n : ℕ} (c : MeridianCircuit (planePoint z) n)
    (hs : ThreePerIdeal D c) :
    (maximalMembers (atypical S.atlas hg)).Finite ∧ ZilberPink.locus (atypical S.atlas hg) ≠ univ :=
  neat_ternary_ideals S z Γ hg hi hf hn hp D
    (ternary_of_three_per_ideal D c (neat_circuit D c ((hn.mono hg).moving D)) hs)

end ZilberPink.Coordinates.BKU
