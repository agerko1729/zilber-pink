import ZilberPink.SpreadEquations
import ZilberPink.SpreadGerms

/-!
# Projection coordinates for a generic fiber and its spread

A collision in the combined coordinates either projects to
a collision in the parameter or compares two points above
one parameter. For the latter, use a closed condition coding
the closure of the collisions on the marked fiber.
-/

namespace ZilberPink.Coordinates.Spread

open ProjectiveModel Set Segre HodgeSum Filter
open scoped Topology

variable {d e : ℕ} (B : ModelObj) (hB : B.M.StableOverAlgebraics)

noncomputable def pairCondition (A : Set B.X) (j : Fin B.n) (q : Fin e → Fin B.n) : Condition where
  B := B.product B
  stable := B.M.stableOverAlgebraics_segre B.M hB hB
  A := closure (B.M.collisions A j q)
  closed := isClosed_closure

namespace Parameter

variable (P : Parameter)

def splitCoordinates (S : Set (P.D.M.Product B.M)) (d e : ℕ) : Set (P.D.M.Product B.M) :=
  {x | ∃ (i : Fin P.D.n) (j : Fin B.n) (u : Fin d → Fin P.D.n) (v : Fin e → Fin B.n),
    x.fst ∈ P.D.M.coordinateTest (P.D.M.arithmeticClosure {P.b}) i u ∧
    x ∈ (P.D.M.segre B.M).coordinateTest S (index i j)
      (Fin.append (fun t => index (u t) j) (fun t => index i (v t)))}

theorem open_splitCoordinates (S : Set (P.D.M.Product B.M)) (d e : ℕ) :
    IsOpen (P.splitCoordinates B S d e) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨i,j,u,v,h,h'⟩
  have ho := (P.D.M.isOpen_coordinateTest (P.D.M.arithmeticClosure {P.b}) i u).preimage (P.D.M.regular_fst B.M).continuous
  filter_upwards [ho.mem_nhds h,((P.D.M.segre B.M).isOpen_coordinateTest _ _ _).mem_nhds h'] with y hy hy'
  exact ⟨i,j,u,v,hy,hy'⟩

theorem mapsTo_splitCoordinates {S : Set (P.D.M.Product B.M)}
    (hs : ∀ σ, MapsTo ((P.D.M.stableOverAlgebraics_segre B.M P.stable hB).act σ) S S)
    (d e : ℕ) (σ : ArithmeticAut) :
    MapsTo ((P.D.M.stableOverAlgebraics_segre B.M P.stable hB).act σ)
      (P.splitCoordinates B S d e) (P.splitCoordinates B S d e) := by
  rintro x ⟨i,j,u,v,h,h'⟩
  refine ⟨i,j,u,v,?_,(P.D.M.stableOverAlgebraics_segre B.M P.stable hB).mapsTo_coordinateTest hs _ _ σ h'⟩
  rw [P.D.M.act_segre B.M P.stable hB]
  exact P.stable.mapsTo_coordinateTest
    (fun τ => mapsTo_iff_image_subset.mpr (P.stable.image_arithmeticClosure {P.b} τ).subset) i u σ h

theorem splitCoordinates_good {S : Set (P.D.M.Product B.M)} :
    P.splitCoordinates B S d e ⊆ (P.D.M.segre B.M).goodCoordinates S (d+e) := by
  rintro x ⟨i,j,u,v,_,h⟩
  exact ⟨_,_,h⟩

theorem splitCoordinates_of_open {U S : Set (P.D.M.Product B.M)} (ho : IsOpen U)
    {x : P.D.M.Product B.M} (hx : x ∈ U) (hg : x ∈ P.splitCoordinates B (U ∩ S) d e) :
    x ∈ P.splitCoordinates B S d e := by
  obtain ⟨i,j,u,v,h,h'⟩ := hg
  exact ⟨i,j,u,v,h,(P.D.M.segre B.M).coordinateTest_of_open ho hx h'⟩

theorem split_product (hc : B.M.ClassicallyCompact) {A : Set B.X} {x : B.X}
    (hcode : ∀ (j : Fin B.n) (q : Fin e → Fin B.n), P.Codes (pairCondition B hB A j q))
    (hb : P.b ∈ P.D.M.goodCoordinates (P.D.M.arithmeticClosure {P.b}) d)
    (hx : x ∈ B.M.goodCoordinates A e)
    {S : Set (P.D.M.Product B.M)} (hS : IsLocallyClosed S)
    (hI : ∀ σ, MapsTo ((P.D.M.stableOverAlgebraics_segre B.M P.stable hB).act σ) S S)
    (hm : MapsTo Product.fst S (P.D.M.arithmeticClosure {P.b}))
    (hA : ∀ u ∈ S, u.fst = P.b → u.snd ∈ A) :
    Product.mk P.b x ∈ P.splitCoordinates B S d e := by
  obtain ⟨i,u,hi,hu⟩ := hb
  obtain ⟨j,v,hj,hv⟩ := hx
  let M := P.D.M
  let N := B.M
  let K := M.segre N
  let Q := K.segre K
  let a : M.Product N := ⟨P.b,x⟩
  let J := Fin.append (fun t => index (u t) j) (fun t => index i (v t))
  let q := fun y => K.chart (index i j) y ∘ J
  have hl (y : M.Product N) (hy : N.rep y.snd j ≠ 0) : left (q y) = M.chart i y.fst ∘ u := by
    funext t
    simp only [q,J,left,Function.comp_apply,Fin.append_left]
    exact congrFun (M.segre_chart_col N hy) (u t)
  have hr (y : M.Product N) (hy : M.rep y.fst i ≠ 0) : right (q y) = N.chart j y.snd ∘ v := by
    funext t
    simp only [q,J,right,Function.comp_apply,Fin.append_right]
    exact congrFun (M.segre_chart_row N hy) (v t)
  let C := K.collisions S (index i j) J
  let f := fun z : K.Product K => z.fst.fst
  let g := fun z : K.Product K => (Product.mk z.fst.snd z.snd.snd : N.Product N)
  let p := fun z : K.Product K => (Product.mk z.fst.fst z.snd.fst : M.Product M)
  have hf : Q.RegularInCharts M f := (M.regular_fst N).comp (K.regular_fst K)
  have hg : Q.RegularInCharts (N.segre N) g := ((M.regular_snd N).comp (K.regular_fst K)).segreMk
    ((M.regular_snd N).comp (K.regular_snd K))
  have hp : Q.RegularInCharts (M.segre M) p := hf.segreMk ((M.regular_fst N).comp (K.regular_snd K))
  let E := {z : K.Product K | z.fst.fst = z.snd.fst}
  have hE : IsClosed E := M.isClosed_segre_diagonal.preimage hp.continuous
  have hsub : C ⊆ p ⁻¹' closure (M.collisions (M.arithmeticClosure {P.b}) i u) ∪ (C ∩ E) := by
    intro z hz
    by_cases he : z ∈ E
    · exact .inr ⟨hz,he⟩
    obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := hz
    obtain ⟨t₁,t₂⟩ := (M.segre_nonzero_iff N).mp h₃
    obtain ⟨s₁,s₂⟩ := (M.segre_nonzero_iff N).mp h₄
    exact .inl (subset_closure ⟨hm h₁,hm h₂,t₁,s₁,
      (hl _ t₂).symm.trans ((congrArg left h₅).trans (hl _ s₂)),he⟩)
  refine ⟨i,j,u,v,⟨hi,hu⟩,(M.segre_nonzero_iff N).mpr ⟨hi,hj⟩,fun hn => ?_⟩
  have ht : Product.mk a a ∈ closure (C ∩ E) := by
    have h := closure_mono hsub hn
    rw [closure_union,(isClosed_closure.preimage hp.continuous).closure_eq] at h
    exact h.resolve_left hu
  have hK := M.stableOverAlgebraics_segre N P.stable hB
  have hQ := K.stableOverAlgebraics_segre K hK hK
  have ha (σ : ArithmeticAut) (z : K.Product K) : hQ.act σ z =
      ⟨⟨P.stable.act σ z.fst.fst,hB.act σ z.fst.snd⟩,⟨P.stable.act σ z.snd.fst,hB.act σ z.snd.snd⟩⟩ := by
    rw [K.act_segre K hK hK,M.act_segre N P.stable hB,M.act_segre N P.stable hB]
  have he (σ : ArithmeticAut) (z : K.Product K) : f (hQ.act σ z) = P.stable.act σ (f z) := by rw [ha]
  have he' (σ : ArithmeticAut) (z : K.Product K) :
      g (hQ.act σ z) = (N.stableOverAlgebraics_segre N hB hB).act σ (g z) := by
    rw [ha,N.act_segre N hB hB]
  have hi' (σ : ArithmeticAut) : MapsTo (hQ.act σ) (C ∩ E) (C ∩ E) := by
    rintro z ⟨hz,hz'⟩
    refine ⟨hK.mapsTo_collisions σ (hI σ) hz,?_⟩
    rw [ha]
    exact congrArg (P.stable.act σ) hz'
  have hk := M.classicallyCompact_segre N P.compact hc
  haveI := Q.compactSpace_points_iff.mpr (K.classicallyCompact_segre K hk hk)
  refine hv ((hcode j v).on_closure hQ hf hg he he'
    ((K.locallyClosed_collisions hS _ _).inter hE.isLocallyClosed) hi' (fun _ h => hm h.1.1) ?_ ht rfl)
  rintro z ⟨⟨h₁,h₂,h₃,h₄,h₅,h₆⟩,hz⟩ hf
  obtain ⟨t₁,t₂⟩ := (M.segre_nonzero_iff N).mp h₃
  obtain ⟨s₁,s₂⟩ := (M.segre_nonzero_iff N).mp h₄
  exact subset_closure ⟨hA _ h₁ hf,hA _ h₂ (hz.symm.trans hf),t₂,s₂,
    (hr _ t₁).symm.trans ((congrArg right h₅).trans (hr _ s₁)),fun h => h₆ (Product.ext hz h)⟩

end Parameter
end ZilberPink.Coordinates.Spread
