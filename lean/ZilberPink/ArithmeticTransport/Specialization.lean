import Mathlib.Topology.LocallyConstant.Basic
import ZilberPink.ArithmeticTransport.Compactness
import ZilberPink.ArithmeticTransport.Conjugation
import ZilberPink.DyadicPullBelyi
import ZilberPink.FamilyComparison.Comparison
import ZilberPink.FamilyComparison.Separated
import ZilberPink.TernaryRigidity.Convergence
import ZilberPink.TernaryRigidity.Orbits
import ZilberPink.TubeEnvelopeDefs

/-!
# Specialization of full marked trace finiteness

A generic fiber has finite full marked orbit precisely when its geometric
orbit is finite and a joined character on another fiber has finite full orbit.
-/

/-!
## Transferring finite complex trace orbits between fibers

A small enough field stabilizer fixes the starting dyadic character.
Every clopen test of the twisted endpoint character is then reachable
from the endpoint. Finiteness of its geometric orbit isolates the value
of each ordinary word
-/

namespace ZilberPink.Energy.Characters.Family
open Function Set Filter RiemannCover Trace Arithmetic Coordinates AffineLine
open scoped Topology
open private ordinary_cast from ZilberPink.FamilyComparison.Comparison
noncomputable section

variable {B : Type} [TopologicalSpace B] {q r l : ℕ} (D : Family B q) (y z : B)
    (V : Variation (model (D.X y).P) r) (W : Variation (model (D.X z).P) l)
local notation "x" => Plane.w (D.X y)
local notation "w" => Plane.w (D.X z)
local notation "v" => RiemannCover.mark x
local notation "u" => RiemannCover.mark w

private theorem mem_of_clopen_tests {S : Set ℚ_[2]} (hs : IsClosed S) (a : ℚ_[2])
    (h : ∀ f : C(ℚ_[2], Fin 2), f a ∈ f '' S) : a ∈ S := by
  classical
  by_contra hn
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (hs.isOpen_compl.mem_nhds hn)
  let F := LocallyConstant.ofIsClopen (IsUltrametricDist.isClopen_ball a ε)
  obtain ⟨b, hb', he⟩ := h ⟨F, F.continuous⟩
  change F b = F a at he
  have hf : F ⁻¹' {0} = Metric.ball a ε := LocallyConstant.ofIsClopen_fiber_zero _
  have ha : F a = 0 := (show a ∈ F ⁻¹' {0} by rw [hf]; exact Metric.mem_ball_self hε)
  exact hb (hf ▸ (show b ∈ F ⁻¹' {0} from he.trans ha)) hb'

private theorem twisted_value {s : baseAut x} {σ : baseAut w} (hc : D.CarriesLabels y z s σ)
    (hj : Joined (⟨y, D.hodgeTrace y V⟩ : (D.sheets ℤ).Total) ⟨z, D.hodgeTrace z W⟩)
    (hW : D.FiniteHodgeOrbit z W) (he : ∀ a, character V x (profiniteAction x s⁻¹ a) = character V x a)
    (g : (D.X z).G) :
    character W w (profiniteAction w σ⁻¹ (eta _ g)) ∈
      (fun χ => (χ g : ℚ_[2])) '' traceOrbit (D.action z) (D.hodgeTrace z W) := by
  refine mem_of_clopen_tests (hW.image _).isClosed _ fun f => ?_
  let a := f ∘ character V x
  let b := f ∘ character W w
  let j := fun t : ℤ => f (t : ℚ_[2])
  have ha : a ∘ eta _ = j ∘ D.hodgeTrace y V := funext fun t => congrArg f (ordinary_cast D y V t)
  have hb : b ∘ eta _ = j ∘ D.hodgeTrace z W := funext fun t => congrArg f (ordinary_cast D z W t)
  have hl : Joined (⟨y, a ∘ eta _⟩ : (D.sheets (Fin 2)).Total) ⟨z, b ∘ eta _⟩ := by
    rw [ha, hb]
    exact ⟨hj.some.map (D.continuous_mapRaw j)⟩
  have ht := hc.joined (f.continuous.comp (continuous_character V x))
    (f.continuous.comp (continuous_character W w)) hl
  have hk : a ∘ profiniteAction x s⁻¹ ∘ eta _ = a ∘ eta _ := funext fun t => congrArg f (he _)
  rw [hk] at ht
  have hh : b ∘ profiniteAction w σ⁻¹ ∘ eta _ ∈ traceOrbit (D.action z) (b ∘ eta _) :=
    D.reached_action z _ ▸ hl.symm.trans ht
  obtain ⟨γ, hγ⟩ := hh
  refine ⟨_,⟨_, mem_range_self γ, rfl⟩, ?_⟩
  exact (congrFun hb (D.action z γ g)).symm.trans (congrFun hγ g)

/-- Field conjugation need only preserve reachability of the realized
finite labels. The hypotheses on the two trace orbits are asymmetric. -/
theorem finite_complex_of_joined
    (hj : Joined (⟨y, D.hodgeTrace y V⟩ : (D.sheets ℤ).Total) ⟨z, D.hodgeTrace z W⟩)
    (hW : D.FiniteHodgeOrbit z W)
    (hV : (traceOrbit (complexAction v) (matrixTrace (V.dyadicPi v))).Finite)
    (h : ∀ᶠ σ in fixing w, ∃ s : baseAut x, s.val = σ.val ∧ D.CarriesLabels y z s σ) :
    (traceOrbit (complexAction u) (matrixTrace (W.dyadicPi u))).Finite := by
  obtain ⟨S, hS⟩ := uniform_parameters v r
  have hm : ∀ᶠ σ in fixing w, ∃ s : baseAut x, D.CarriesLabels y z s σ⁻¹ ∧
      ∀ a, character V x (profiniteAction x s⁻¹ a) = character V x a := by
    obtain ⟨T, hT⟩ := h
    refine ⟨S ∪ T, fun σ hσ => ?_⟩
    have ht : ∀ t ∈ T, (σ⁻¹).val t = t := fun t ht =>
      σ.val.symm_apply_eq.mpr (hσ _ (Finset.mem_union_right S ht)).symm
    obtain ⟨s, hs, hc⟩ := hT σ⁻¹ ht
    have he : (s⁻¹).val = σ.val := by rw [Subgroup.coe_inv, hs, Subgroup.coe_inv, inv_inv]
    refine ⟨s, hc, fun a => ?_⟩
    have hfix : ∀ t ∈ S, (s⁻¹).val t = t := fun t ht =>
      (congrArg (fun f : ℂ ≃+* ℂ => f t) he).trans (hσ _ (Finset.mem_union_left T ht))
    have hk := hS s⁻¹ hfix r le_rfl V hV ((planeEquiv v).symm a)
    change character V x (profiniteAction x s⁻¹ (planeEquiv v ((planeEquiv v).symm a))) = character V x a at hk
    rwa [MulEquiv.apply_symm_apply] at hk
  apply finite_of_eventual_words W u
  intro g
  let A := (fun χ => (χ g : ℚ_[2])) '' traceOrbit (D.action z) (D.hodgeTrace z W)
  let a := character W w (eta _ g)
  have hs : IsClosed (A \ {a}) := ((hW.image _).subset diff_subset).isClosed
  have ha : a ∉ A \ {a} := fun h => h.2 rfl
  have ht := (continuous_character W w).continuousAt.tendsto.comp (tendsto_action_fixing w (eta _ g))
  filter_upwards [hm, ht.eventually (hs.isOpen_compl.eventually_mem ha)] with σ hσ ht
  obtain ⟨s, hc, he⟩ := hσ
  have hg := twisted_value D y z V W hc hj hW he g
  rw [inv_inv] at hg
  by_contra hn
  exact ht ⟨hg, hn⟩

end
end ZilberPink.Energy.Characters.Family

/-!
## The full marked field action and its restriction over an algebraic line
-/

namespace ZilberPink
open Set Function RiemannCover Coordinates AffineLine Arithmetic
noncomputable section
variable {P : Finset ℂ} {r : ℕ}

namespace Coordinates.AffineLine

def FullOrbit (V : Variation (model P) r) (x : Space P) : Prop :=
  (traceOrbit (complexAction x) (matrixTrace (V.dyadicPi x))).Finite

open private exists_restriction from ZilberPink.TraceCorrespondence.Transfer

theorem fullOrbit_iff_returns (hp : ∀ z ∈ P, IsAlgebraic ℚ z)
    {x : Space P} (hx : IsAlgebraic ℚ (planePoint x).val) (V : Variation (model P) r) :
    FullOrbit V x ↔ HodgeReturns hp hx V := by
  rw [←finite_traceOrbit_iff_hodgeReturns]
  refine ⟨fun h => finite_of_complex x _ h hp hx, fun h => h.subset ?_⟩
  rintro _ ⟨σ, rfl⟩
  obtain ⟨g, hg⟩ := exists_restriction σ.val
  let t : galoisGroup (planePoint x) := ⟨g, σ, hg⟩
  refine ⟨t, ?_⟩
  have he : AffineLine.galoisAction hp hx t = complexAction x σ :=
    congrArg (MulAut.congr (planeEquiv x).symm) (RiemannCover.galoisAction_eq hp hx t σ hg)
  change matrixTrace (V.dyadicPi x) ∘ AffineLine.galoisAction hp hx t =
    matrixTrace (V.dyadicPi x) ∘ complexAction x σ
  rw [he]

end Coordinates.AffineLine

/-- At an algebraic puncture configuration the three-point test suffices at every complex mark. -/
theorem RiemannCover.ThreePointReturns.full {y : Space Fricke.points} {hy : IsAlgebraic ℚ (planePoint y).val}
    (h : ThreePointReturns hy) (hp : ∀ z ∈ P, IsAlgebraic ℚ z)
    (V : Variation (model P) r) (x : Space P) : FullOrbit V x := by
  obtain ⟨a, ha, hb⟩ := Specialization.algebraic_near (AffineLine.coord x)
    ((PathCover.isOpen_punctured P).mem_nhds (coord_notMem x))
  let z := AffineLine.of a ha
  exact finite_complex_change V z x ((fullOrbit_iff_returns hp (x := z) hb V).mpr (h.line hp (x := z) hb V))

end
end ZilberPink

/-!
## Specialization of full marked trace finiteness

Compare two characters joined in the covering of integral traces of the
parameter space. A finite geometric orbit is essential. We compare
marked field actions without identifying arithmetic étale groups
-/

namespace ZilberPink.Energy.Characters.Family.ChartFamily
open Function Set Filter Coordinates RiemannCover AffineLine
noncomputable section
variable {T : ModelObj} {q : ℕ} {D : Family T.M.Points q} {j : Fin T.n}
    (L : D.ChartFamily j) (hj : ∀ t, T.M.rep t j ≠ 0)
    {y z : T.M.Points} {k r : ℕ} {V : Variation (model (D.X y).P) k}
    {W : Variation (model (D.X z).P) r}
local notation "x" => RiemannCover.mark (Plane.w (D.X y))
local notation "w" => RiemannCover.mark (Plane.w (D.X z))

include L hj

theorem specialize (h : D.TraceJoined V W) (hW : D.FiniteHodgeOrbit z W)
    (hV : FullOrbit V x) : FullOrbit W w := by
  exact D.finite_complex_of_joined y z V W h hW hV (L.eventual_labels hj y z)

/-- At a generic endpoint the two finiteness hypotheses are also necessary. -/
theorem specialize_iff (hz : T.M.arithmeticClosure {T.M.value z} = univ) (h : D.TraceJoined V W) :
    FullOrbit W w ↔ D.FiniteHodgeOrbit z W ∧ FullOrbit V x := by
  letI := T.smooth.2.locPathConnected_points
  constructor
  · intro he
    have hg := (Family.RealizesTransport.orbit_bound D z W (L.realizesTransport (hj _) hz) he).1
    exact ⟨hg, L.specialize hj (y := z) (z := y) (V := W) (W := V) h.symm ((D.finite_iff_joined h).mpr hg) he⟩
  exact fun ⟨hg, hv⟩ => L.specialize hj h hg hv

end
end ZilberPink.Energy.Characters.Family.ChartFamily

namespace ZilberPink.Coordinates.TubeModel.Envelope
open Energy.Characters RiemannCover AffineLine
noncomputable section
variable {P : Finset ℂ} {w : ℂ} (D : Envelope P w) (hw : IsAlgebraic ℚ w)
include hw

theorem full_iff_specialization {y : D.T.M.Points} {k r : ℕ}
    (V : Variation (model (D.F.X y).P) k) (W : Variation (model (D.F.X D.b).P) r)
    (h : D.F.TraceJoined V W) :
    FullOrbit W (RiemannCover.mark (D.F.X D.b).w) ↔
      (coefficientOrbit W (D.F.X D.b).w).Finite ∧ FullOrbit V (RiemannCover.mark (D.F.X y).w) := by
  rw [(D.chartFamily hw).specialize_iff D.hj D.generic h, D.finite_iff_stableBetti W (RiemannCover.mark (D.F.X D.b).w),
    stableBetti_iff_coefficient_orbit W (D.F.X D.b).w]

end
end ZilberPink.Coordinates.TubeModel.Envelope
