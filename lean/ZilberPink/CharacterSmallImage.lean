import ZilberPink.ParameterImageCore
import ZilberPink.ZariskiDensity
import ZilberPink.CharacterOpenImage
import ZilberPink.CharacterRootNearby
import ZilberPink.ParameterCurveModel
import ZilberPink.DirichletHarmonicSign
import ZilberPink.DirichletIterationSign

/-!
# From a fixed reduction to finite integral trace orbit on the image of a small curve
-/

/-!
## Classical density on the source and finite index on the image
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

namespace Equation

open Coordinates ProjectiveModel Topology
namespace ImageCore
variable {A B : ModelObj} {f : A.X → B.X} {hf : A.M.RegularInCharts B.M f} (R : ImageCore hf)

theorem dense : DenseRange R.source.regular.onPoints := by
  let H := R.source
  have he : range H.regular.onPoints = A.M.value ⁻¹' ((whole A.X : Set A.X) \ H.Uᶜ) := by
    ext v
    constructor
    · rintro ⟨x,hx⟩
      have hv : A.M.value v ∈ range H.val := ⟨H.B.M.value x,congrArg A.M.value hx⟩
      rw [H.range_val] at hv
      exact ⟨hv.2,not_not.mpr hv.1⟩
    intro hv
    obtain ⟨x,hx⟩ := H.range_val.ge ⟨not_not.mp hv.2,hv.1⟩
    exact ⟨H.B.M.point x,congrArg A.M.point hx⟩
  have hn : ¬ (whole A.X : Set A.X) ⊆ H.Uᶜ := by
    obtain ⟨x,hx,hy⟩ := H.nonempty
    exact fun h => h hy hx
  intro v
  rw [he,A.M.closure_diff H.isOpen.isClosed_compl hn]
  exact mem_univ _

theorem index (u : R.source.B.M.Points) : (FundamentalGroup.map R.regular.onPoints u).range.FiniteIndex :=
  R.regular.finiteIndex_of_denseRange R.onto.denseRange u

theorem commutes (u : R.source.B.M.Points) :
    R.target.regular.onPoints (R.regular.onPoints u) = hf.onPoints (R.source.regular.onPoints u) :=
  congrArg B.M.point (congrFun R.square (R.source.B.M.value u))

end ImageCore

end Equation
end
end ZilberPink.Energy.Characters

/-!
## Finiteness on the image after moving the label by arbitrarily little
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

namespace Family
variable {B C U A : Type} [TopologicalSpace B] [LocPathConnectedSpace B]
    [TopologicalSpace C] [LocPathConnectedSpace C] [TopologicalSpace U] [LocPathConnectedSpace U]
    {q : ℕ} (D : Family B q) (E : Family C q) (f : C(U,B)) (g : C(U,C))

theorem finite_near_image (h : (D.pull f).X = (E.pull g).X) (hf : DenseRange f)
    (hi : ∀ u, (FundamentalGroup.map g u).range.FiniteIndex)
    (b : (D.sheets A).Total) (hb : D.stabilizer b = ⊤) {N : Set (D.sheets A).Total} (hN : N ∈ 𝓝 b) :
    ∃ a : ((D.pull f).sheets A).Total, Joined b (D.forward f a) ∧ D.forward f a ∈ N ∧
      let c := E.forward g (relabel h a)
      ((E.sheets A).reached c c.proj).Finite ∧
        ((E.sheets A).reached c c.proj).ncard ≤ (FundamentalGroup.map g a.proj).range.index := by
  let H := D.system b
  have hn : D.includeSystem b ⁻¹' N ∈ 𝓝 (D.start b) :=
    (D.continuous_include b).continuousAt.preimage_mem_nhds hN
  have hh := H.covering.isOpenMap.image_mem_nhds hn
  obtain ⟨_,⟨⟨x,t⟩,ht,rfl⟩,u,hu⟩ := mem_closure_iff_nhds.mp (hf b.proj) _ hh
  change f u = x at hu
  subst x
  let a : ((D.pull f).sheets A).Total := ⟨u,t.val⟩
  exact ⟨a,t.property,ht,D.finite_on_image E f g h a hb t.property (hi u)⟩

end Family
end
end ZilberPink.Energy.Characters

/-!
## Transferring a fixed character to a smooth open part of an algebraic image
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

namespace Equation

open Coordinates
namespace ImageCore
variable {A B : ModelObj} {f : A.X → B.X} {hf : A.M.RegularInCharts B.M f} (R : ImageCore hf)
    {W : Type} [TopologicalSpace W] (j : A.M.Points ≃ₜ W)

def into : C(R.source.B.M.Points,W) := (⟨j,j.continuous⟩ : C(A.M.Points,W)).comp R.source.regular.onPoints

theorem dense_into : DenseRange (R.into j) := j.surjective.denseRange.comp R.dense j.continuous

variable {q : ℕ} (D : Family W q) (E : Family B.M.Points q)
    (he : ∀ u, D.X (j u) = E.X (hf.onPoints u))

def imageFamily : Family R.target.B.M.Points q := E.pull R.target.regular.onPoints

include he in
theorem same : (D.pull (R.into j)).X = ((R.imageFamily E).pull R.regular.onPoints).X := by
  funext u
  exact (he _).trans (congrArg E.X (R.commutes u)).symm

variable [LocPathConnectedSpace W] {K : Type}

include he in
theorem finite_open (c : (D.sheets K).Total) (h : D.stabilizer c = ⊤)
    {N : Set (D.sheets K).Total} (hN : N ∈ 𝓝 c) :
    ∃ a : ((D.pull (R.into j)).sheets K).Total, Joined c (D.forward (R.into j) a) ∧
      D.forward (R.into j) a ∈ N ∧
      let β := (R.imageFamily E).forward R.regular.onPoints (Family.relabel (R.same j D E he) a)
      (((R.imageFamily E).sheets K).reached β β.proj).Finite := by
  letI := R.source.B.smooth.2.locPathConnected_points
  letI := R.target.B.smooth.2.locPathConnected_points
  obtain ⟨a,ha,hn,hf',_⟩ := D.finite_near_image (R.imageFamily E) (R.into j) R.regular.onPoints
    (R.same j D E he) (R.dense_into j) R.index c h hN
  exact ⟨a,ha,hn,hf'⟩

end ImageCore
end Equation
end
end ZilberPink.Energy.Characters

/-!
## Passing the character estimate to the algebraic image of a parameter curve
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Separation Polynomial
namespace Equation

open Coordinates
namespace System.Labels
variable {P : Finset ℂ} {n q : ℕ} {S : System P n} {b : S.graph} (L : S.Labels b q)
    {B : ModelObj} {f : (S.curveModel b).X → B.X}
    (hf : (S.curveModel b).M.RegularInCharts B.M f) (E : Family B.M.Points q)
    (he : ∀ u, L.family.X ((S.points b).symm u) = E.X (hf.onPoints u))

/-- One smooth open of the image closure works for every neighborhood of the label. -/
def FiniteNear (c : (L.family.sheets ℤ).Total) : Prop :=
  ∃ R : ImageCore (A := S.curveModel b) (B := B) hf, ∀ N ∈ 𝓝 c,
    let j := (S.points b).symm
    ∃ a : ((L.family.pull (R.into j)).sheets ℤ).Total, Joined c (L.family.forward (R.into j) a) ∧
      L.family.forward (R.into j) a ∈ N ∧
      let β := (R.imageFamily E).forward R.regular.onPoints (Family.relabel (R.same j L.family E he) a)
      (((R.imageFamily E).sheets ℤ).reached β β.proj).Finite

theorem finiteNear_of_fixed (c : (L.family.sheets ℤ).Total) (hc : L.family.stabilizer c = ⊤) :
    L.FiniteNear hf E he c := by
  obtain ⟨R⟩ := exists_imageCore (A := S.curveModel b) (B := B) hf
  exact ⟨R,fun _ hN => R.finite_open (S.points b).symm L.family E he c hc hN⟩

end System.Labels

theorem eventually_finite_on_image {l : Filter ℕ} {u k : ℕ → ℕ} (q r n : ℕ) (hq : 0 < q)
    (hu : Tendsto u l atTop) (hk : Subpower l k u)
    {X : Plane} {χ : X.G → ℤ} (hχ : Positive X r χ) (ha : TraceOver X r χ) :
    ∀ᶠ i in l, ∀ (P : Finset ℂ) (S : System P n) (b : S.graph) (L : S.Labels b q)
      (c : (L.family.sheets ℤ).Total) (T : Finset ℂ)
      (B : ModelObj) (f : (S.curveModel b).X → B.X) (hf : (S.curveModel b).M.RegularInCharts B.M f)
      (E : Family B.M.Points q) (he : ∀ u, L.family.X ((S.points b).symm u) = E.X (hf.onPoints u)),
      (∀ j, SmallEquation (k i) (S.p j)) → P.Nonempty → T.card ≤ k i →
      (∀ z ∈ T, Clearing (k i) (k i) z) → P ⊆ deleted S.p T →
      Clearing (k i) (k i) (S.toLine b c.proj).val → NearTrace X χ (L.family.X c.proj) c.label →
      L.family.HasRoundHarmonic (L.branches hq) c r →
      L.family.stabilizer (L.family.reduced (u i) c) = ⊤ → L.FiniteNear hf E he c := by
  filter_upwards [eventually_fixed_near q r n hq hu hk hχ ha] with i hi P S b L c T B f hf E he
  intro hp hn hT ht hs hx hy hh hb
  exact L.finiteNear_of_fixed hf E he c (hi P S b L c T hp hn hT ht hs hx hy
    (L.family.roundSolutions_of_harmonic (L.branches hq) c hh) hb)

end Equation
end
end ZilberPink.Energy.Characters

/-! ## The trace orbit on the image -/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Separation Polynomial
namespace Equation

namespace System.Labels
variable {P : Finset ℂ} {n q : ℕ} {S : System P n} {b : S.graph}
    (L : S.Labels b q) (c : (L.family.sheets ℤ).Total)

theorem fixed_of_small {m r k : ℕ} (hq : 0 < q) (hm : UniformAt (budget q r n k) m)
    (a : L.SmallTest c r k)
    (hf : L.family.stabilizer (L.family.reduced m c) = ⊤) : L.family.stabilizer c = ⊤ := by
  obtain ⟨T,hT,ht,he⟩ := a.extra
  exact L.fixed hq a.nonempty a.small hT ht he hm c a.parameter a.positive a.integral a.initial a.inverse hf
    (L.family.reciprocalSign (S.component b).1 (L.branches hq) c a.positive)

end System.Labels

theorem eventually_fixed_of_small {l : Filter ℕ} {u k : ℕ → ℕ} (q r n : ℕ) (hq : 0 < q)
    (hu : Tendsto u l atTop) (hk : Subpower l k u) :
    ∀ᶠ i in l, ∀ (P : Finset ℂ) (S : System P n) (b : S.graph) (L : S.Labels b q)
      (c : (L.family.sheets ℤ).Total), L.SmallTest c r (k i) →
      L.family.stabilizer (L.family.reduced (u i) c) = ⊤ → L.family.stabilizer c = ⊤ := by
  filter_upwards [eventual_budget q r n hu hk] with i hi P S b L c ha hf
  exact L.fixed_of_small c hq hi ha hf

/-- The curve, equations, local labels and center may all vary with the precision. -/
theorem eventually_fixed_of_nearTrace {l : Filter ℕ} {u k : ℕ → ℕ} (q r n : ℕ) (hq : 0 < q)
    (hu : Tendsto u l atTop) (hk : Subpower l k u)
    {X : Plane} {χ : X.G → ℤ} (hχ : Positive X r χ) (ha : TraceOver X r χ) :
    ∀ᶠ i in l, ∀ (P : Finset ℂ) (S : System P n) (b : S.graph) (L : S.Labels b q)
      (c : (L.family.sheets ℤ).Total) (T : Finset ℂ),
      (∀ j, SmallEquation (k i) (S.p j)) → P.Nonempty → T.card ≤ k i →
      (∀ z ∈ T, Clearing (k i) (k i) z) → P ⊆ deleted S.p T →
      Clearing (k i) (k i) (S.toLine b c.proj).val → NearTrace X χ (L.family.X c.proj) c.label →
      L.family.stabilizer (L.family.reduced (u i) c) = ⊤ → L.family.stabilizer c = ⊤ := by
  obtain ⟨t,ht⟩ := uniform_near hχ ha
  have hh := eventually_fixed_of_small q r n hq hu (hk.max (subpower_const hu t))
  filter_upwards [hh] with i hi P S b L c T hp hn hT hs hP hw hx hf
  obtain ⟨hpos,htr,he,hv⟩ := ht _ _ hx
  have hb := le_max_left (k i) t
  have hc : (t:ℝ) ≤ (max (k i) t : ℕ) := by exact_mod_cast le_max_right (k i) t
  refine hi P S b L c ?_ hf
  exact ⟨hn,fun j => (hp j).mono hb,⟨T,hT.trans hb,fun z hz => (hs z hz).mono hb hb,hP⟩,
    hw.mono hb hb,hpos,htr,he.trans hc,hv.trans hc⟩

open Coordinates

theorem eventually_finite_image {l : Filter ℕ} {u k : ℕ → ℕ} (q r n : ℕ) (hq : 0 < q)
    (hu : Tendsto u l atTop) (hk : Subpower l k u)
    {X : Plane} {χ : X.G → ℤ} (hχ : Positive X r χ) (ha : TraceOver X r χ) :
    ∀ᶠ i in l, ∀ (P : Finset ℂ) (S : System P n) (b : S.graph) (L : S.Labels b q)
      (c : (L.family.sheets ℤ).Total) (T : Finset ℂ)
      (B : ModelObj) (f : (S.curveModel b).X → B.X) (hf : (S.curveModel b).M.RegularInCharts B.M f)
      (E : Family B.M.Points q) (he : ∀ u, L.family.X ((S.points b).symm u) = E.X (hf.onPoints u)),
      (∀ j, SmallEquation (k i) (S.p j)) → P.Nonempty → T.card ≤ k i →
      (∀ z ∈ T, Clearing (k i) (k i) z) → P ⊆ deleted S.p T →
      Clearing (k i) (k i) (S.toLine b c.proj).val → NearTrace X χ (L.family.X c.proj) c.label →
      L.family.stabilizer (L.family.reduced (u i) c) = ⊤ → L.FiniteNear hf E he c := by
  filter_upwards [eventually_fixed_of_nearTrace q r n hq hu hk hχ ha] with i hi P S b L c T B f hf E he
  intro hp hn hT ht hs hx hy hb
  exact L.finiteNear_of_fixed hf E he c (hi P S b L c T hp hn hT ht hs hx hy hb)

end Equation

end
end ZilberPink.Energy.Characters
