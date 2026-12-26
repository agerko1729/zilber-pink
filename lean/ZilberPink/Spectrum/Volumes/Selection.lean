import ZilberPink.Spectrum.Volumes.Packets
import ZilberPink.Spectrum.Volumes.Experiment

/-!
# Packets along an inclusion of number fields

The arithmetic rows can use a coefficient field presented
inside the complex numbers or an abstract isomorphic copy.
Specify the inclusion and the embedding of the original
field by ring maps. Choosing the image of a square root of
minus one distinguishes the two representatives of every
place in the packet.
-/

namespace ZilberPink.Spectrum.Adelic
open NumberField MeasureTheory Module Thermal.Places
noncomputable section

variable {K L : Type*} [Field K] [Field L] (f : K →+* L) (σ : K →+* ℂ)

def extensions : Set (L →+* ℂ) := {ρ | ρ.comp f = σ}

theorem extensions_oriented {i : K} (hi : σ i = Complex.I) :
    extensions f σ ⊆ oriented (f i) :=
  fun _ h => (RingHom.congr_fun h i).trans hi

theorem representative_extends {i : K} (hi : σ i = Complex.I) {ρ : L →+* ℂ}
    (hρ : ρ (f i) = Complex.I) (hw : InfinitePlace.mk ρ ∈ InfinitePlace.mk '' extensions f σ) :
    ρ.comp f = σ := by
  obtain ⟨j,hj,hv⟩ := hw
  rw [← injective_on (f i) (extensions_oriented f σ hi hj) hρ hv]
  exact hj

variable [NumberField K] [NumberField L]

/-- Count the extensions as algebra homomorphisms for the two
algebra structures induced by the specified maps. -/
theorem extensions_degree :
    (extensions f σ).ncard * finrank ℚ K = finrank ℚ L := by
  letI : Algebra K L := f.toAlgebra
  letI : Algebra K ℂ := σ.toAlgebra
  let e : (L →ₐ[K] ℂ) ≃ ↥(extensions f σ) :=
    { toFun := fun ρ => ⟨ρ.toRingHom,RingHom.ext fun a => ρ.commutes a⟩
      invFun := fun ρ => ⟨ρ.val,fun a => RingHom.congr_fun ρ.property a⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change Nat.card ↥(extensions f σ) * _ = _
  rw [← Nat.card_congr e,Nat.card_eq_fintype_card,AlgHom.card,mul_comm,finrank_mul_finrank]

end
end ZilberPink.Spectrum.Adelic

namespace ZilberPink.Spectrum.Adelic
open NumberField MeasureTheory Module Thermal.Places
noncomputable section
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Scaling L]
    {W : Config ℂ → ℝ} {F : ModularFamily L W} {τ : ℝ}
    [MeasurableSpace (InfinitePlace L)] [MeasurableSingletonClass (InfinitePlace L)]
    [MeasurableSpace (Evaluation F τ)] (μ : ProbabilityMeasure (Evaluation F τ))
    (f : K →+* L) (σ : K →+* ℂ) {i : K} (hi : σ i = Complex.I)

include hi in
theorem scalarPacket_mass :
    (infiniteLaw μ).real (Prod.fst ⁻¹' (InfinitePlace.mk '' extensions f σ)) = 2 / (finrank ℚ K : ℝ) := by
  classical
  let S := InfinitePlace.mk '' extensions f σ
  have hs := S.toFinite
  have h := sum_measureReal_preimage_singleton (μ:=infiniteLaw μ) hs.toFinset
    (fun w _ => (measurableSet_singleton w).preimage measurable_fst)
  rw [hs.coe_toFinset] at h
  change (infiniteLaw μ).real (Prod.fst ⁻¹' S) = _
  rw [← h]
  have he := extensions_oriented f σ hi
  calc
    _ = ∑ _ ∈ hs.toFinset, (2:ℝ)/(finrank ℚ L) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      obtain ⟨ρ,hρ,rfl⟩ := hs.mem_toFinset.mp hv
      rw [infiniteLaw_weight,mult_two (f i) (he hρ)]
      norm_num
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,← Set.ncard_eq_toFinset_card S hs,
        show S.ncard = (extensions f σ).ncard from ((injective_on (f i)).mono he).ncard_image]
      have hL : (finrank ℚ L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
      have hK : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
      field_simp
      exact_mod_cast extensions_degree f σ

/-- The joint law retains the local evaluation in each sample. -/
def scalarPacket : Thermal.Packet (infiniteLaw μ) (2 / (finrank ℚ K : ℝ)) where
  event := Prod.fst ⁻¹' (InfinitePlace.mk '' extensions f σ)
  measurable := (InfinitePlace.mk '' extensions f σ).toFinite.measurableSet.preimage measurable_fst
  delta_pos := div_pos two_pos (Nat.cast_pos.mpr finrank_pos)
  mass := (scalarPacket_mass μ f σ hi).ge

end
end ZilberPink.Spectrum.Adelic

/-!
## Simultaneous matrix tests

At each outer parameter the coefficient field is fixed. Both places
stabilize as the cloud grows. The chosen pair of samples is common
to every test and replica. Auxiliary events may be prescribed when
their probabilities tend to one at each fixed outer parameter.
-/

namespace ZilberPink.Spectrum.Adelic.MatrixRun

open NumberField Thermal MeasureTheory Filter
open scoped Topology
noncomputable section

variable {I H : Type*} {l : Filter I} {u : Ultrafilter H} {t : I → Scale}
    {K : I → Type*} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, Scaling (K i)] [∀ i, IsTotallyComplex (K i)]
    {B : H → ℕ} (P : ∀ i h, MatrixRun (K i) (t i) (B h))
    (M : ∀ i, ℕ → ℕ → H → ScoredMatrix (K i))
    {copies : ℕ → ℝ} (hn : ∀ n, 0 < copies n)
    (R : I → ℕ → ℝ) (hr : ∀ i j, 0 < R i j)

def readings (i : I) (j n : ℕ) (h : H) : (P i h).experiment.Test :=
  (P i h).test (M i j n h) (hn n) (R i j) (hr i j)

/-- The constant is independent of both limits and of the replica.
Absolute offsets and the cloud threshold may depend on the replica. -/
def Controlled (l : Filter I) (u : Ultrafilter H) (t : I → Scale)
    (copies : ℕ → ℝ) (B : H → ℕ) : Prop :=
  ∀ j, ∃ C ≥ (1:ℝ), ∀ᶠ i in l, ∀ n, ∃ A w c : ℝ, 0 ≤ w ∧
    ∀ᶠ h in (u : Filter H), ∃ D, (M i j n h).Controls (t i) (copies n) (B h) C A w c (R i j) D

local notation "F" => readings P M hn R hr

theorem estimates (hB : Tendsto B (u : Filter H) atTop)
    (h : Controlled M R l u t copies B) :
    ∀ j, ∃ C ≥ (1:ℝ), ∀ᶠ i in l, ∀ n, ∀ᶠ b in (u : Filter H),
      (∫ z, (F i j n b).error z ∂(P i b).experiment.law) ≤ 12*C^2*(t i).rate ∧
      |(F i j n b).S.spectrum.center| ≤ (C+(1+C)*C+C^3/2)*(t i).signal := by
  intro j
  obtain ⟨C,hC,hh⟩ := h j
  refine ⟨C+1,by linarith,hh.mono fun i hi n => ?_⟩
  obtain ⟨A,w,c,hw,he⟩ := hi n
  have ha := eventually_estimate (K:=K i) (t:=t i) (hn n) hC A w c hw
  filter_upwards [(tendsto_natCast_atTop_atTop.comp hB).eventually ha,he] with b hb hd
  obtain ⟨D,hD⟩ := hd
  exact (hb (P i b) (M i j n b) (R i j) (hr i j) D hD).2

theorem growth (h : Controlled M R l u t copies B) :
    Experiment.Growth F l u copies (fun b => B b) := by
  intro j
  obtain ⟨C,hC,hh⟩ := h j
  refine ⟨C,hC,hh.mono fun i hi n => ?_⟩
  obtain ⟨A,w,c,hw,he⟩ := hi n
  refine ⟨A,w,c,hw,he.mono fun b hd => ?_⟩
  obtain ⟨D,hD⟩ := hd
  exact ⟨D,hD.mode,hD.cut,(P i b).test_temperature _ (hn n) _ (hr i j),hD.flag,hD.row,
    hD.signal,hD.total,((P i b).test_budget _ (hn n) _ (hr i j)).le.trans hD.price⟩

def places {L : Type*} [Field L] [NumberField L] [Scaling L] [IsTotallyComplex L]
    {s : Scale} {b : ℝ} (Q : MatrixRun L s b) (x : Q.experiment.Sample) :
    InfinitePlace L × InfinitePlace L := (x.1.val.1,x.2.val.1)

theorem select (hB : Tendsto B (u : Filter H) atTop)
    (k : I → ℕ) (hk : Tendsto k l atTop)
    (hc : Tendsto (fun i => (t i).cost) l (𝓝 0)) (h : Controlled M R l u t copies B)
    (T : ∀ i, ℕ → ∀ b, Set (P i b).experiment.Sample) (hm : ∀ i j b, MeasurableSet (T i j b))
    (ht : ∀ i j, Tendsto (fun b => (P i b).experiment.law.real (T i j b)) (u : Filter H) (𝓝 1)) :
    ∃ (x : ∀ i b, (P i b).experiment.Sample)
      (e : ∀ i, InfinitePlace (K i) × InfinitePlace (K i)) (q : I → ℕ → ℕ) (m : I → ℕ),
      Tendsto m l atTop ∧ (∀ i n, n ≤ q i n) ∧
      (∀ i, ∀ᶠ b in (u : Filter H), (P i b).places (x i b) = e i) ∧
      (∀ i j, ∀ᶠ b in (u : Filter H), x i b ∈ T i j b) ∧
      (∀ i n, ∀ᶠ b in (u : Filter H), ∀ j < m i,
        (F i j (q i n) b).error (x i b) < 1 / ((m i : ℝ)+1)) :=
  Experiment.select_of_growth F hn B hB k hk hc (growth P M hn R hr h) T hm ht
    (fun i b => (P i b).places)

end
end ZilberPink.Spectrum.Adelic.MatrixRun

/-!
## Extending oriented packets to a larger coefficient field

The lifts of distinct embeddings of the same orientation occupy
disjoint places. The mass of the whole packet is therefore
independent of the degree of the coefficient field. Both packets
can use the same choice of representatives, even if they overlap.
-/

namespace ZilberPink.Spectrum.Adelic
open NumberField MeasureTheory Module Thermal.Places
noncomputable section

variable {K L : Type*} [Field K] [Field L] (f : K →+* L) (S : Set (K →+* ℂ))
  {i : K} (hS : S ⊆ oriented i)

def packetPlaces := InfinitePlace.mk '' {ρ : L →+* ℂ | ρ.comp f ∈ S}

include hS in
theorem packet_representative {ρ : L →+* ℂ} (hρ : ρ (f i) = Complex.I)
    (hw : InfinitePlace.mk ρ ∈ packetPlaces f S) : ρ.comp f ∈ S := by
  obtain ⟨j,hj,hv⟩ := hw
  rw [← injective_on (f i) (hS hj) hρ hv]
  exact hj

variable [NumberField K] [NumberField L] [Scaling L]
  {W : Config ℂ → ℝ} {F : ModularFamily L W} {τ : ℝ}
  [MeasurableSpace (InfinitePlace L)] [MeasurableSingletonClass (InfinitePlace L)]
  [MeasurableSpace (Evaluation F τ)] (μ : ProbabilityMeasure (Evaluation F τ))

include hS in
theorem packetPlaces_mass :
    (infiniteLaw μ).real (Prod.fst ⁻¹' packetPlaces f S) =
      2*S.ncard / (finrank ℚ K : ℝ) := by
  classical
  letI := Fintype.ofFinite ↥S
  let E := fun j : ↥S => (scalarPacket μ f j.val (hS j.property)).event
  have hu : Prod.fst ⁻¹' packetPlaces f S = ⋃ j, E j := by
    ext z
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨ρ,hρ,hv⟩
      exact ⟨⟨ρ.comp f,hρ⟩,ρ,rfl,hv⟩
    rintro ⟨j,ρ,hρ,hv⟩
    exact ⟨ρ,show ρ.comp f ∈ S by rw [hρ]; exact j.property,hv⟩
  have hp : Pairwise (fun a b => Disjoint (E a) (E b)) := by
    intro a b hn
    apply Set.disjoint_left.mpr
    rintro z ⟨ρ,hρ,hv⟩ hz
    have he := representative_extends f b.val (hS b.property)
      (extensions_oriented f a.val (hS a.property) hρ) (hv ▸ hz)
    exact hn (Subtype.ext (hρ.symm.trans he))
  have hm (j : ↥S) : (infiniteLaw μ).real (E j) = 2 / (finrank ℚ K : ℝ) :=
    scalarPacket_mass μ f j.val (hS j.property)
  rw [hu, measureReal_iUnion_fintype hp (fun j => (scalarPacket μ f j.val (hS j.property)).measurable)]
  simp_rw [hm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  change (S.ncard:ℝ) * (2 / _) = _
  ring

def unionPacket {δ : ℝ} (hδ : 0 < δ) (h : δ ≤ 2*S.ncard / (finrank ℚ K : ℝ)) :
    Thermal.Packet (infiniteLaw μ) δ where
  event := Prod.fst ⁻¹' packetPlaces f S
  measurable := (packetPlaces f S).toFinite.measurableSet.preimage measurable_fst
  delta_pos := hδ
  mass := h.trans_eq (packetPlaces_mass f S hS μ).symm

end
end ZilberPink.Spectrum.Adelic

namespace ZilberPink.Spectrum.Adelic.MatrixRun
open NumberField MeasureTheory Thermal Thermal.Places Module
noncomputable section

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Scaling L]
    [IsTotallyComplex L] {W : Config ℂ → ℝ} (F : ModularFamily L W)
    (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
    (hm : F.IsMinimal) (h₂ : Phase.TwoWeights L)
    (f : K →+* L) (S T : Set (K →+* ℂ)) {i : K} (hS : S ⊆ oriented i) (hT : T ⊆ oriented i)
    (t : Scale) (hs : t.delta ≤ 2*S.ncard / (finrank ℚ K : ℝ))
    (ht : t.delta ≤ 2*T.ncard / (finrank ℚ K : ℝ))

local instance : MeasurableSpace (InfinitePlace L) := ⊤
local instance {Z : Config ℂ → ℝ} {G : ModularFamily L Z} {τ : ℝ} :
    MeasurableSpace (Evaluation G τ) := borel _
local instance {Z : Config ℂ → ℝ} {G : ModularFamily L Z} {τ : ℝ} :
    BorelSpace (Evaluation G τ) := ⟨rfl⟩

/-- Condition one stationary experiment on the two complete packets. -/
def fromPackets {B : ℝ} (hB : 0 < B) : MatrixRun L t B :=
  let p := stationary_bridges F hw hd hm (temperature_pos zero_lt_one hB) h₂
  ⟨hB,W,F,hw,hd,p.choose,p.choose_spec.2.2.2,
    unionPacket f S hS p.choose t.delta_pos hs,unionPacket f T hT p.choose t.delta_pos ht⟩

local notation "P" => fromPackets F hw hd hm h₂ f S T hS hT t hs ht

theorem fromPackets_places {B : ℝ} (hB : 0 < B) (z : (P hB).experiment.Sample) :
    ((P hB).places z).1 ∈ packetPlaces f S ∧ ((P hB).places z).2 ∈ packetPlaces f T :=
  ⟨z.1.property,z.2.property⟩

/-- One set of representatives works for every cloud size and sample. -/
theorem fromPackets_representatives :
    ∃ j : InfinitePlace L → (L →+* ℂ),
      (∀ v, InfinitePlace.mk (j v) = v ∧ j v (f i) = Complex.I) ∧
      ∀ (B : ℝ) (hB : 0 < B) (z : (P hB).experiment.Sample),
        (j ((P hB).places z).1).comp f ∈ S ∧ (j ((P hB).places z).2).comp f ∈ T := by
  have hne : S.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn] at hs
    simp at hs
    exact (not_le_of_gt t.delta_pos) hs
  obtain ⟨σ,hσ⟩ := hne
  have hi : i^2 = -1 := σ.injective (by rw [map_pow,show σ i = Complex.I from hS hσ,
    Complex.I_sq, map_neg, map_one])
  obtain ⟨j,hj,_⟩ := representatives (f i) (by rw [← map_pow,hi,map_neg,map_one])
  refine ⟨j,hj,fun B hB z => ?_⟩
  obtain ⟨ha,hb⟩ := fromPackets_places F hw hd hm h₂ f S T hS hT t hs ht hB z
  exact ⟨packet_representative f S hS (hj _).2 ((hj _).1.symm ▸ ha),
    packet_representative f T hT (hj _).2 ((hj _).1.symm ▸ hb)⟩

theorem fromPackets_law {B : ℝ} (hB : 0 < B) :
    let Q := P hB
    let τ := temperature 1 B
    let ν : Measure (Evaluation Q.F τ) := Q.μ
    ν.Regular ∧ (∀ a, Measure.map (shift Q.F Q.hw Q.hd τ a) ν = ν) ∧
    (∀ (C : Config ℂ) (X : Regular C.leg L),
      Summable (contribution Q.F τ Q.μ C X) ∧ 0 ≤ ∑' v, contribution Q.F τ Q.μ C X v) := by
  have h := (stationary_bridges F hw hd hm (temperature_pos zero_lt_one hB) h₂).choose_spec
  exact ⟨h.1,h.2.1,h.2.2.1⟩

end
end ZilberPink.Spectrum.Adelic.MatrixRun
