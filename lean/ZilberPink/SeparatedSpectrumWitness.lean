import ZilberPink.SeparatedSpectrumOrbit
import ZilberPink.RigidDataPoles
import ZilberPink.TubeHorizontalFull

/-!
# A separated conjugate equation on the same integral Betti level
-/

namespace ZilberPink.ScottMotion.SeparatedSpectrum

open Set Function Filter Matrix Coordinates PathCover Fuchsian Fuchsian.Infinitesimal
open Equations Equations.Filtered PlaneVariation ConjugateReturn AffineLine
open Energy.Characters LogDegree ArithmeticKernel FrameTuple FreeCoordinates GaugeFamily
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r h l : ℕ} {P Q : Finset ℂ} {x : punctured P}
    {V : Variation (model P) r} {A : ℂ → Mat r}
    {d : Fin r → ℤ} {W : Slots d l → Ring h} {s : Fin l → Fin h} {u : Vec h}

open TubeModel

def poleSlot (d : Fin r → ℤ) (l b : ℕ) (i : Fin l) : Fin (size d l b 0) :=
  Fintype.equivFin (Packet d l (count r b 0)) (.inr (.inl i))

theorem poles_apply (d : Fin r → ℤ) (l b : ℕ) (a : Vec (size d l b 0)) :
    polesOf d l b 0 a = a ∘ poleSlot d l b := rfl

/-- The quantitative condition concerns the entire unmarked tuple.
The initial comparison matrix is unrestricted. -/
structure Eligible (V : Variation (model P) r) (x : punctured P)
    (d : Fin r → ℤ) (l b : ℕ) (a : Vec (size d l b 0)) : Prop where
  zero_mem : 0 ∈ P
  one_mem : 1 ∈ P
  rank : ¬ RankBound P 1
  ordinary : IsAlgebraic ℚ x.val
  weight : V.weight = 0
  full : V.FullMonodromyLie (smooth P) (ClosedFamily.mark x)
  dimension : V.monodromyDimension (ClosedFamily.mark x) = r
  poles : Finset.univ.image (polesOf d l b 0 a) = P
  distinct : Injective (polesOf d l b 0 a)
  denominator : scalarPart (basis (primary d l b 0) a) = polePolynomial P
  normal : NormalSplit P (coeff (primary d l b 0) a) d
  realized : Nonempty (Realization V (coeff (primary d l b 0) a))
  separated : Separation.SeparatedOn (parameterClosure a) a

private theorem dimension_transport {S : Set (Path x x)} {U : Variation (model Q) r}
    {y : punctured Q} {f : Path x x → Path y y} (hc : Transported V x S U y f) (hg : Generates S) :
    U.monodromyDimension (ClosedFamily.mark y) = V.monodromyDimension (ClosedFamily.mark x) := by
  have he := hc.algebraicMonodromy_eq hg
  have hl : lieSpace (U.rational_algebraicMonodromy (ClosedFamily.mark y)) =
      lieSpace (V.rational_algebraicMonodromy (ClosedFamily.mark x)) :=
    SetLike.coe_injective (congrArg lie he)
  unfold Variation.monodromyDimension
  rw [hl]

theorem exists_separated (hi : AlgebraicIsolatedPoles) (hz : 0 ∈ P) (ho : 1 ∈ P)
    (hr : ¬ RankBound P 1) (hx : IsAlgebraic ℚ x.val) (hw : V.weight = 0)
    (hf : V.FullMonodromyLie (smooth P) (ClosedFamily.mark x))
    (hm : V.monodromyDimension (ClosedFamily.mark x) = r) :
    ∃ (d : Fin r → ℤ) (b : ℕ) (a : Vec (size d P.card b 0)) (σ : ArithmeticAut)
      (Q : Finset ℂ) (U : Variation (model Q) r) (y : punctured Q),
      Nonempty (Realization V (coeff (primary d P.card b 0) a)) ∧
      NormalSplit P (coeff (primary d P.card b 0) a) d ∧ Q = P.image σ ∧
      y.val = x.val ∧ Eligible U y d P.card b (σ ∘ a) := by
  obtain ⟨d,Y,Z,T,e,b,L,N,n,C,S,hS,H⟩ := exists_hodge_chart V x hx (0 : Vec 0)
  letI := hS
  obtain ⟨R,hs,hg⟩ := exists_generating_loops P x
  let v := polesOf d P.card b 0 ∘ source C
  have hc : Finset.univ.image (v 0) = P := H.central
  have ha : ContinuousAt v 0 := continuousAt_pi.mpr fun i => (H.poles i).analyticAt C.analytic |>.continuousAt
  have hV := ha.eventually (near_full hs hg H.nearby.self_of_nhds.1.distinct hc hf)
  have hA := Exceptional.approach_separated H hi hi.threePointConnections
    (f:=id) (FrameTuple.regular_base _ _ C.g) hx hs hg
  obtain ⟨t,⟨hl,_,ht,σ,hσ⟩,hn,hcar,hfull⟩ :=
    (hA.and_eventually (H.nearby.and ((H.carries_equation R hs hg).and hV))).exists
  obtain ⟨U,y,f,hU,hu⟩ := hcar hl
  change σ ∘ source C 0 = source C t at hσ
  change Separation.SeparatedOn (parameterClosure (source C 0)) (source C t) at ht
  have hp : H.deleted t = P.image σ := by
    change Finset.univ.image (v t) = P.image σ
    have hv : v t = σ ∘ v 0 := by
      unfold v
      simp only [Function.comp_apply,← hσ,poles_apply,Function.comp_assoc]
    rw [hv,← Finset.image_image,hc]
  have h₀ := H.based
  have hy : base _ _ (unmark N (pack (allData Y (numbered P) b Z T (0 : Vec 0)) L)) = source C 0 := by
    rw [source,Function.comp_apply,C.center,base_unmark]
  obtain ⟨B,_⟩ := h₀.realized
  have hB : Nonempty (Realization V (coeff (primary d P.card b 0) (source C 0))) := by
    rw [← hy];exact ⟨B⟩
  refine ⟨d,b,source C 0,σ,H.deleted t,U,y,hB,hy ▸ h₀.normal,hp,hu.1,?_⟩
  rw [hσ]
  refine ⟨?_,?_,?_,hu.1.symm ▸ hx,hu.2.1.trans hw,hfull _ rfl _ _ _ hu,
    (dimension_transport hu hg).trans hm,rfl,hn.1.distinct,hn.1.denominator,hn.1.normal,hU,?_⟩
  · rw [hp];exact Finset.mem_image.mpr ⟨0,hz,map_zero σ⟩
  · rw [hp];exact Finset.mem_image.mpr ⟨1,ho,map_one σ⟩
  · rw [hp];exact fun h => hr (image_rank σ 1 h)
  refine ⟨fun _ _ h => h,?_⟩
  obtain ⟨j,hj⟩ := ht.2
  refine ⟨j,hj.mono fun k hk p hp => ?_⟩
  rintro ⟨z,hz,he⟩
  exact hk p hp ⟨z,fun q hq h₀ => hz q hq (ht.1 q hq h₀),he⟩

end
end ZilberPink.ScottMotion.SeparatedSpectrum
